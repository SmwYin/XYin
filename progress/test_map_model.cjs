'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const MapModel = require('./web/map-model.js');
const Model = require('./web/model.js');

function fixture() {
  return {
    categories: [
      {id:'formathlib',label:'My shared library',description:''},
      {id:'phd',label:'PhD',description:''}, {id:'nfil',label:'NFIL',description:'Future work'},
    ],
    projects: [
      {id:'analysis',label:'Analysis',description:'Shared analysis',categoryId:'formathlib',parentId:null},
      {id:'foundation',label:'Foundation',description:'Research foundations',categoryId:'phd',parentId:null},
      {id:'qexp',label:'q-expansion',description:'',categoryId:'phd',parentId:'foundation'},
      {id:'cox',label:'Cox',description:'',categoryId:'phd',parentId:null},
    ],
    assignments: [
      {pattern:'XYin/ForMathlib/**',projectId:'analysis',approachId:null},
      {pattern:'XYin/PhD/QExp/**',projectId:'qexp',approachId:null},
      {pattern:'XYin/PhD/Cox/**',projectId:'cox',approachId:null},
    ],
    overrides:{}, relations:[],
  };
}
const file = (name, imports = []) => ({path:`${name.replaceAll('.', '/')}.lean`,module:name,imports});
const edge = (graph, from, to) => graph.edges.find(item => item.from === from && item.to === to);
const node = (graph, id) => graph.nodes.find(item => item.id === id);

test('routes aggregate direct imports across subprojects, including direct Mathlib bypass', () => {
  const config = fixture(), snapshot = {files:[
    file('XYin.ForMathlib.Basic',['Mathlib.Analysis.Basic']),
    file('XYin.PhD.QExp.Basic',['XYin.ForMathlib.Basic','Mathlib.NumberTheory.Basic']),
    file('XYin.PhD.QExp.More',['XYin.ForMathlib.Basic']),
    file('XYin.PhD.Cox.Main',['XYin.PhD.QExp.Basic']),
  ]};
  const graph = MapModel.build(config,snapshot);
  assert.equal(edge(graph,'research:foundation','library:analysis').imports.length,2);
  assert.deepEqual(edge(graph,'research:foundation','mathlib').imports.map(item=>item.module),['Mathlib.NumberTheory.Basic']);
  assert.equal(edge(graph,'research:cox','mathlib'),undefined,'no invented transitive routes');
  assert.equal(edge(graph,'research:cox','research:foundation').imports[0].targetPath,'XYin/PhD/QExp/Basic.lean');
  assert.equal(graph.edges.some(item=>item.from==='mathlib'),false,'Mathlib sources are not scanned');
  assert.deepEqual(node(graph,'research:foundation').projectIds,['foundation','qexp']);
});

test('manual file assignments and labels determine project grouping without changing physical layers', () => {
  const config=fixture();
  config.projects.find(item=>item.id==='cox').label='My chosen title';
  config.overrides['XYin/PhD/QExp/Basic.lean']={projectId:'cox',approachId:null};
  config.overrides['XYin/ForMathlib/Basic.lean']={projectId:'qexp',approachId:null};
  config.overrides['XYin/PhD/Cox/Main.lean']={projectId:'analysis',approachId:null};
  const graph=MapModel.build(config,{files:[file('XYin.PhD.QExp.Basic',['XYin.ForMathlib.Basic']),file('XYin.ForMathlib.Basic'),file('XYin.PhD.Cox.Main')]});
  assert.equal(node(graph,'research:cox').label,'My chosen title');
  assert.equal(node(graph,'library:foundation').kind,'library');
  assert.equal(node(graph,'research:analysis').kind,'research');
  assert.match(node(graph,'library:foundation').notes[0],/manually categorised under PhD/);
  assert.match(node(graph,'research:analysis').notes[0],/physically outside ForMathlib/);
  assert.ok(edge(graph,'research:cox','library:foundation'));
  assert.equal(graph.nodes.flatMap(item=>item.files).length,3);
});

test('unassigned files stay visible in their physical layer and receive import warnings', () => {
  const config=fixture();config.assignments=[];
  const violation={path:'XYin/ForMathlib/Basic.lean',module:'XYin.PhD.Unknown',line:7};
  const graph=MapModel.build(config,{files:[file('XYin.ForMathlib.Basic',['XYin.PhD.Unknown']),file('XYin.PhD.Unknown')],forMathlibImportCheck:{violations:[violation]}});
  assert.deepEqual(node(graph,'unassigned:library').warnings,[violation]);
  assert.equal(node(graph,'unassigned:research').files.length,1);
  assert.deepEqual(edge(graph,'unassigned:library','unassigned:research').imports,[{path:violation.path,module:violation.module,targetPath:'XYin/PhD/Unknown.lean',warning:true,line:7}]);
});

test('module component boundaries and escaped names distinguish Mathlib from unrelated imports', () => {
  const imports=['Mathlib','Mathlib.Analysis.Basic','«Mathlib».«Analysis».Basic','MathlibExtra.Basic','«Mathlib.Basic»','XYin.«ForMathlib».Basic'];
  const graph=MapModel.build(fixture(),{files:[file('XYin.ForMathlib.Basic'),file('XYin.PhD.QExp.Main',imports)]});
  assert.deepEqual(edge(graph,'research:foundation','mathlib').imports.map(item=>item.module),['Mathlib','Mathlib.Analysis.Basic','«Mathlib».«Analysis».Basic']);
  assert.deepEqual(graph.unresolvedImports.map(item=>item.module),['MathlibExtra.Basic','«Mathlib.Basic»']);
  assert.equal(node(graph,'external'),undefined);
  assert.equal(edge(graph,'research:foundation','library:analysis').imports[0].targetPath,'XYin/ForMathlib/Basic.lean');
});

test('boundary evidence retains escaped offending modules even in legacy normalised imports', () => {
  const source=file('XYin.ForMathlib.Basic',['Mathlib.Invalid','XYin.ForMathlibExtra.Invalid']);
  const violations=[{path:source.path,module:'«Mathlib.Invalid»',line:2},{path:source.path,module:'XYin.ForMathlibExtra.Invalid',line:3}];
  const graph=MapModel.build(fixture(),{files:[source],forMathlibImportCheck:{violations}});
  assert.equal(edge(graph,'library:analysis','mathlib'),undefined);
  assert.ok(graph.unresolvedImports.every(item=>item.warning));
  assert.equal(graph.unresolvedImports.length,2);
  assert.equal(node(graph,'library:analysis').warnings.length,2);
});

test('raw scanner entries preserve quoted names and every source occurrence outside ForMathlib', () => {
  const source=file('XYin.PhD.QExp.Main',['Mathlib.Foo','Mathlib.Analysis.Basic','XYin.ForMathlib.Basic']);
  source.importEntries=[
    {module:'«Mathlib.Foo»',line:2},
    {module:'«Mathlib».«Analysis».Basic',line:3},
    {module:'XYin.«ForMathlib».Basic',line:4},
    {module:'XYin.«ForMathlib».Basic',line:5},
  ];
  const graph=MapModel.build(fixture(),{files:[source,file('XYin.ForMathlib.Basic')]});
  assert.equal(graph.unresolvedImports.length,1);
  assert.equal(graph.unresolvedImports[0].module,'«Mathlib.Foo»');
  assert.equal(graph.unresolvedImports[0].line,2);
  assert.equal(graph.unresolvedImports[0].path,source.path);
  assert.deepEqual(edge(graph,'research:foundation','mathlib').imports.map(item=>[item.module,item.line]),[['«Mathlib».«Analysis».Basic',3]]);
  assert.deepEqual(edge(graph,'research:foundation','library:analysis').imports.map(item=>[item.targetPath,item.line]),[['XYin/ForMathlib/Basic.lean',4],['XYin/ForMathlib/Basic.lean',5]]);
});

test('internal imports remain inspectable, while recorded project relationships do not create routes', () => {
  const config=fixture();config.relations=[{fromApproachId:'one',toApproachId:'two',kind:'alternative'}];
  const graph=MapModel.build(config,{files:[file('XYin.PhD.QExp.Basic'),file('XYin.PhD.QExp.Main',['XYin.PhD.QExp.Basic'])]});
  assert.equal(graph.edges.length,1);
  assert.equal(edge(graph,'research:foundation','research:foundation').imports[0].targetPath,'XYin/PhD/QExp/Basic.lean');
});

test('empty configured projects and categories are explicit placeholders with no dependencies', () => {
  const graph=MapModel.build(fixture(),{files:[]});
  assert.deepEqual(graph.edges,[]);
  assert.equal(node(graph,'library:analysis').categoryLabel,'My shared library');
  assert.equal(node(graph,'research:foundation').files.length,0);
  assert.equal(node(graph,'category:nfil').label,'NFIL');
  assert.equal(node(graph,'category:nfil').projectId,null);
  assert.equal(node(graph,'external'),undefined);
});

test('evidenced external modules are separate from missing local and unknown modules', () => {
  const graph=MapModel.build(fixture(),{files:[file('XYin.PhD.Cox.Main',['Aesop','XYin.Missing','Lean.Typo'])],
    importResolution:{externalModules:[{module:'Aesop',package:'aesop',evidenceKind:'installed-source'}]}});
  assert.equal(node(graph,'external').kind,'external');
  assert.equal(node(graph,'external').label,'External dependencies');
  assert.deepEqual(node(graph,'external').moduleNames,['Aesop']);
  assert.ok(edge(graph,'research:cox','external').imports.every(item=>item.targetPath===null));
  assert.equal(edge(graph,'research:cox','external').imports[0].package,'aesop');
  assert.deepEqual(graph.unresolvedImports.map(item=>item.module),['Lean.Typo','XYin.Missing']);
  assert.ok(graph.unresolvedImports.every(item=>item.from==='research:cox'&&item.path==='XYin/PhD/Cox/Main.lean'));
  assert.equal(graph.edges.length,1,'unresolved imports do not create an island or route');
});

test('external evidence uses exact components and remains scoped to its source environment', () => {
  const prefix='XYin/PhD/Cox/';
  const source=file('XYin.PhD.Cox.Main');
  source.importEntries=[{module:'«ModularCurves».«GroupScheme».Basic',line:8},
    {module:'«ModularCurves.GroupScheme.Basic»',line:9},{module:'ModularCurves.GroupScheme.Typo',line:10}];
  const graph=MapModel.build(fixture(),{files:[source,file('XYin.PhD.QExp.Main',['ModularCurves.GroupScheme.Basic'])],
    importResolution:{externalModules:[{module:'ModularCurves.GroupScheme.Basic',package:'AINTLIB',sourcePrefix:prefix,
      environment:'test-environment',evidenceKind:'recorded-build',evidencePath:'receipt.json'}]}});
  assert.deepEqual(edge(graph,'research:cox','external').imports,[{path:source.path,module:'«ModularCurves».«GroupScheme».Basic',
    targetPath:null,warning:false,line:8,package:'AINTLIB',environment:'test-environment',evidencePath:'receipt.json',evidenceKind:'recorded-build'}]);
  assert.equal(edge(graph,'research:foundation','external'),undefined);
  assert.equal(graph.unresolvedImports.length,3);
  assert.ok(graph.unresolvedImports.some(item=>item.module==='ModularCurves.GroupScheme.Typo'));
});

test('missing local modules cannot be reclassified by external evidence and old scans request a refresh', () => {
  const source=file('XYin.ForMathlib.Basic',['XYin.Missing','Lean.Meta.Native']);
  const graph=MapModel.build(fixture(),{files:[source],importResolution:{externalModules:[
    {module:'XYin.Missing',package:'unexpected'},{module:'Lean.Meta.Native',package:'Lean',evidenceKind:'installed-source'},
  ]}});
  assert.deepEqual(node(graph,'external').moduleNames,['Lean.Meta.Native']);
  assert.equal(graph.unresolvedImports[0].module,'XYin.Missing');
  assert.equal(graph.unresolvedImports[0].warning,true);
  assert.equal(edge(graph,'library:analysis','external').imports[0].warning,true);
  const old=MapModel.build(fixture(),{files:[source]});
  assert.equal(node(old,'external'),undefined);
  assert.match(old.unresolvedImports.find(item=>item.module==='Lean.Meta.Native').reason,/Refresh scan/);
});

test('exact-source evidence does not leak into another importer or a similarly named directory', () => {
  const source=file('XYin.PhD.Cox.Main',['Lean.Meta.Native','Aesop']);
  const other=file('XYin.PhD.Cox.Other',['Lean.Meta.Native']);
  const similar=file('XYin.PhD.CoxExtra.Main',['Aesop']);
  const graph=MapModel.build(fixture(),{files:[source,other,similar],importResolution:{externalModules:[
    {module:'Lean.Meta.Native',package:'Lean',sourcePath:source.path,evidenceKind:'installed-source'},
    {module:'Aesop',package:'aesop',sourcePrefix:'XYin/PhD/Cox',evidenceKind:'installed-source'},
  ]}});
  assert.deepEqual(edge(graph,'research:cox','external').imports.map(item=>item.module),['Aesop','Lean.Meta.Native']);
  assert.deepEqual(graph.unresolvedImports.map(item=>item.path),[other.path,similar.path]);
});

test('AINTLIBDrafts aliases identify retained local files only within the separate bridge scope', () => {
  const prefix='XYin/PhD/ModularCurves/ModularPolynomialCurve/AINTLIBDrafts/';
  const retained=name=>({path:prefix+name+'.lean',module:'XYin.PhD.ModularCurves.ModularPolynomialCurve.AINTLIBDrafts.'+name,imports:[]});
  const source=retained('Main'),target=retained('DVRPlace');
  source.importEntries=[{module:'AINTLIBDrafts.DVRPlace',line:8},{module:'«AINTLIBDrafts».«DVRPlace»',line:9},
    {module:'AINTLIBDrafts.Missing',line:10},{module:'AINTLIBDrafts.Nested.Basic',line:11},
    {module:'AINTLIBDrafts.«Nested/Basic»',line:12}];
  const nested={path:prefix+'Nested/Basic.lean',module:'XYin.PhD.ModularCurves.ModularPolynomialCurve.AINTLIBDrafts.Nested.Basic',imports:[]};
  const config=fixture();config.assignments.push({pattern:prefix+'**',projectId:'cox',approachId:null});
  const outside=file('XYin.PhD.QExp.Main',['AINTLIBDrafts.DVRPlace']);
  const graph=MapModel.build(config,{files:[source,target,nested,outside]});
  const imports=edge(graph,'research:cox','research:cox').imports;
  assert.equal(imports.length,2);
  assert.ok(imports.every(item=>item.targetPath===target.path&&item.resolution==='local-alias'&&item.environment==='aintlib-bridge'));
  assert.deepEqual(imports.map(item=>[item.module,item.line]),[['AINTLIBDrafts.DVRPlace',8],['«AINTLIBDrafts».«DVRPlace»',9]]);
  assert.equal(graph.unresolvedImports.length,4);
  assert.match(graph.unresolvedImports.find(item=>item.path===outside.path).reason,/outside its scope/);
  assert.equal(node(graph,'external'),undefined);
});

test('nested and similarly named directories do not inherit the direct-file bridge alias', () => {
  const root='XYin/PhD/ModularCurves/ModularPolynomialCurve/AINTLIBDrafts';
  const target={path:root+'/Basic.lean',module:'XYin.PhD.ModularCurves.ModularPolynomialCurve.AINTLIBDrafts.Basic',imports:[]};
  const sources=[root+'/Nested/Main.lean',root+'Extra/Main.lean'].map(path=>({path,module:path.slice(0,-5).replaceAll('/','.'),imports:['AINTLIBDrafts.Basic']}));
  const graph=MapModel.build(fixture(),{files:[target,...sources]});
  assert.equal(graph.edges.length,0);
  assert.equal(graph.unresolvedImports.length,2);
});

test('recorded bridge external evidence does not extend to nested draft sources', () => {
  const prefix='XYin/PhD/ModularCurves/ModularPolynomialCurve/AINTLIBDrafts/';
  const sources=[prefix+'Main.lean',prefix+'Nested/Main.lean'].map(path=>({path,module:path.slice(0,-5).replaceAll('/','.'),imports:['ModularCurves.Moduli.Coarse']}));
  const graph=MapModel.build(fixture(),{files:sources,importResolution:{externalModules:[{
    module:'ModularCurves.Moduli.Coarse',package:'AINTLIB',sourcePrefix:prefix,
    environment:'aintlib-bridge',evidenceKind:'recorded-build',evidencePath:'receipt.json',
  }]}});
  const evidence=graph.edges.flatMap(route=>route.imports);
  assert.equal(evidence.length,1);
  assert.equal(evidence[0].path,sources[0].path);
  assert.equal(graph.unresolvedImports.length,1);
  assert.equal(graph.unresolvedImports[0].path,sources[1].path);
  assert.match(graph.unresolvedImports[0].reason,/source environment/);
});

test('construction is deterministic and does not mutate configuration or snapshot', () => {
  const config=fixture(),snapshot={files:[file('XYin.PhD.Cox.Main',['Mathlib','Mathlib']),file('XYin.ForMathlib.Basic')]};
  const before=JSON.stringify({config,snapshot});
  const freeze=value=>{if(value&&typeof value==='object'){Object.freeze(value);Object.values(value).forEach(freeze);}};
  freeze(config);freeze(snapshot);
  const first=MapModel.build(config,snapshot);
  assert.equal(JSON.stringify({config,snapshot}),before);
  assert.deepEqual(MapModel.build({...config,projects:[...config.projects].reverse()},{files:[...snapshot.files].reverse()}),first);
  assert.equal(edge(first,'research:cox','mathlib').imports.length,1);
});

test('current repository files are represented exactly once and every route has a scanned source', () => {
  const config=JSON.parse(fs.readFileSync(path.join(__dirname,'config.json'),'utf8'));
  const snapshot=JSON.parse(fs.readFileSync(path.join(__dirname,'snapshot.json'),'utf8'));
  const graph=MapModel.build(config,snapshot),paths=graph.nodes.flatMap(item=>item.files.map(file=>file.path));
  assert.deepEqual(paths.sort(),snapshot.files.map(file=>file.path).sort());
  const scanned=new Set(paths),ids=new Set(graph.nodes.map(item=>item.id));
  for(const route of graph.edges){assert.ok(ids.has(route.from)&&ids.has(route.to));for(const evidence of route.imports)assert.ok(scanned.has(evidence.path));}
});

test('dashboard entries and reading chart links resolve in the current layout', () => {
  const config = require('./config.json'), snapshot = require('./snapshot.json');
  const paths = new Set(snapshot.files.map(file => file.path));
  const modules = new Set(snapshot.files.map(file => file.module));
  for (const group of config.approaches) for (const entry of group.entryModules) {
    const name = group.environmentId === 'aintlib'
      ? 'XYin.PhD.ModularCurves.ModularPolynomialCurve.' + entry : entry;
    assert.ok(modules.has(name), name);
  }
  const source = fs.readFileSync(path.join(__dirname, 'web/map.js'), 'utf8');
  for (const [, file] of source.matchAll(/'((?:XYin|XYinTest)\/[^']+\.lean)'/g)) {
    assert.ok(paths.has(file), file);
  }
  assert.equal(Model.isForMathlibPath('XYin/ForMathlib.lean'), true);
  assert.equal(Model.isForMathlibPath('XYin/ForMathlibExtra.lean'), false);
});

test('Cox uses the active meromorphy modules independently of tests and modular curves', () => {
  const config = require('./config.json'), snapshot = require('./snapshot.json');
  const modules = new Map(snapshot.files.map(file => [file.module, file]));
  const active = new Set(config.approaches.filter(a => a.role === 'active').map(a => a.id));
  const visited = new Set();
  function visit(name) {
    if (visited.has(name)) return;
    const file = modules.get(name);
    assert.ok(file, name);
    assert.doesNotMatch(name, /^XYinTest\b|^XYin\.PhD\.ModularCurves\b/);
    assert.notEqual(name, 'XYin.PhD.Cox.Theorem11_1.Integrality');
    if (/^XYin\.PhD\.(Meromorphic|ModularFunctions)\./.test(name)) {
      assert.ok(active.has(Model.assignment(config, file.path).approachId), name);
    }
    visited.add(name);
    for (const dep of file.imports) if (/^XYin(Test)?\b/.test(dep)) visit(dep);
  }
  visit('XYin.PhD.Cox');
  for (const name of ['XYin.PhD.Cox.Theorem11_1.Main',
                      'XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.MeromorphicField',
                      'XYin.ForMathlib.NumberTheory.ModularFunctions.Algebra',
                      'XYin.ForMathlib.NumberTheory.ModularFunctions.Congruence',
                      'XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.ModularFunction',
                      'XYin.ForMathlib.Geometry.Manifold.Meromorphic.Basic',
                      'XYin.ForMathlib.Geometry.Manifold.Meromorphic.NormalForm',
                      'XYin.ForMathlib.Analysis.Complex.UpperHalfPlane.Meromorphic']) {
    assert.ok(visited.has(name), name);
  }
});

test('shared cusp functions, coefficient conditions and lattice j have the correct owners', () => {
  const config = require('./config.json'), snapshot = require('./snapshot.json');
  const modules = new Map(snapshot.files.map(file => [file.module, file]));
  const q = 'XYin.ForMathlib.NumberTheory.ModularForms.QExpansion.';
  const j = 'XYin.ForMathlib.NumberTheory.ModularFunctions.JFunction.';
  const series = 'XYin.ForMathlib.RingTheory.PowerSeries.HasCoeffsIn';
  for (const [name, owner] of [
    [q + 'CuspFunction', 'fm-qexp'], [q + 'Coefficients', 'fm-qexp'],
    [series, 'fm-coeffs'], [j + 'Lattice', 'fm-j'],
    ['XYinTest.ModularForms.QExpansion', 'phd-qexp'],
  ]) {
    assert.ok(modules.has(name), name);
    assert.equal(Model.assignment(config, modules.get(name).path).approachId, owner, name);
  }
  assert.ok(modules.get(q + 'Coefficients').imports.includes(series));
  for (const dep of modules.get(series).imports) assert.doesNotMatch(dep, /\.ModularForms\./);
  const removed = config.migrations.find(m => m.id === 'migration-qexp-basic').sourcePaths;
  for (const file of snapshot.files) assert.ok(!removed.includes(file.path), file.path);
});

test('shared modular functions and the germ field retain their research comparisons', () => {
  const config = require('./config.json'), snapshot = require('./snapshot.json');
  const files = new Set(snapshot.files.map(file => file.path));
  for (const id of ['migration-meromorphic-field', 'migration-modular-functions']) {
    const migration = config.migrations.find(item => item.id === id);
    for (const file of migration.sourcePaths) assert.ok(!files.has(file), file);
    for (const file of migration.targetPaths) {
      assert.ok(files.has(file), file);
      const expected = id === 'migration-meromorphic-field' ? 'fm-mero-germ' :
        file.endsWith('/JFunction/ModularFunction.lean') ? 'fm-j' : 'fm-mf';
      assert.equal(Model.assignment(config, file).approachId, expected, file);
    }
  }
  for (const target of ['modular-function-api', 'meromorphic-germ-field']) {
    const groups = config.approaches.filter(group => group.targetId === target);
    assert.deepEqual(groups.map(group => group.role).sort(), ['active', 'alternative']);
    for (const group of groups) {
      const prefix = group.role === 'active' ? 'XYin.ForMathlib.' : 'XYin.PhD.';
      for (const name of group.entryModules) assert.ok(name.startsWith(prefix), name);
    }
  }
  for (const [file, expected] of [
    ['XYin/ForMathlib/NumberTheory/ModularFunctions/LaurentQExpansion/Basic.lean', 'fm-laurent'],
    ['XYin/PhD/ModularFunctions/JFunction/LevelN.lean', 'phd-j'],
    ['XYin/PhD/Meromorphic/Germ/Divisor.lean', 'mmero-germ'],
  ]) {
    assert.ok(files.has(file), file);
    assert.equal(Model.assignment(config, file).approachId, expected, file);
  }
});

test('manifold meromorphy belongs to the shared library and keeps its scoped comparison', () => {
  const config = require('./config.json'), snapshot = require('./snapshot.json');
  const files = new Set(snapshot.files.map(file => file.path));
  const migration = config.migrations.find(item => item.id === 'migration-manifold-meromorphy');
  for (const file of migration.sourcePaths) assert.ok(!files.has(file), file);
  for (const file of migration.targetPaths) {
    assert.ok(files.has(file), file);
    const assignment = Model.assignment(config, file);
    const project = file.startsWith('XYin/ForMathlib/Geometry/')
      ? 'fm-geometry-meromorphic' : 'fm-analysis-meromorphic';
    assert.equal(assignment.projectId, project, file);
    assert.equal(config.approaches.find(group => group.id === assignment.approachId).role, 'shared');
  }
  const target = 'scalar-one-dimensional-meromorphy';
  const routes = config.approaches.filter(group => group.targetId === target);
  assert.deepEqual(routes.map(group => group.role).sort(), ['active', 'alternative']);
  const comparison = config.relations.find(link => link.id === 'mmero-equivalence');
  assert.equal(comparison.fromApproachId, routes.find(group => group.role === 'alternative').id);
  assert.equal(comparison.toApproachId, routes.find(group => group.role === 'active').id);
});

test('project views partition descendants, direct files and physical overrides without changing configuration', () => {
  const config=fixture();
  config.projects.push({id:'nested',label:'Nested topic',description:'',categoryId:'phd',parentId:'qexp'},
    {id:'empty',label:'Future topic',description:'',categoryId:'phd',parentId:'foundation'});
  const direct=file('XYin.PhD.Direct'),nested=file('XYin.PhD.QExp.Nested'),child=file('XYin.PhD.QExp.Basic');
  const shared=file('XYin.ForMathlib.Moved');
  config.overrides[direct.path]={projectId:'foundation',approachId:null};
  config.overrides[nested.path]={projectId:'nested',approachId:null};
  config.overrides[shared.path]={projectId:'foundation',approachId:null};
  const snapshot={files:[shared,nested,child,direct]},before=JSON.stringify({config,snapshot});
  const view=MapModel.projectView(config,snapshot,{projectId:'foundation',kind:'research'});
  assert.equal(view.valid,true);
  assert.deepEqual(view.nodes.filter(n=>n.type==='project').map(n=>n.projectId),['empty','qexp']);
  assert.deepEqual(node(view,'project:research:qexp').files.map(f=>f.path),[child.path,nested.path]);
  assert.equal(node(view,'project:research:empty').files.length,0);
  assert.equal(node(view,'file:'+direct.path).filePath,direct.path);
  assert.deepEqual(view.nodes.flatMap(n=>n.files.map(f=>f.path)).sort(),view.files.map(f=>f.path).sort());
  assert.equal(view.files.length,3);
  const physical=MapModel.projectView(config,snapshot,{projectId:'foundation',kind:'library'});
  assert.deepEqual(physical.files.map(f=>f.path),[shared.path]);
  assert.ok(physical.nodes.every(n=>n.kind==='library'));
  assert.equal(JSON.stringify({config,snapshot}),before);
  const next=MapModel.projectView(config,snapshot,node(view,'project:research:qexp').scope);
  assert.deepEqual(next.breadcrumbs.map(item=>item.label),['Repository map','Foundation','q-expansion']);
  assert.deepEqual(next.parentScope,{projectId:'foundation',kind:'research'});
  assert.equal(node(next,'project:research:nested').files.length,1);
});

test('only multiple explicit routes to a valid shared target become Approach nodes', () => {
  const config=fixture();
  config.targets=[{id:'goal',projectId:'cox',label:'The theorem'},{id:'single',projectId:'cox',label:'Another goal'},
    {id:'foreign',projectId:'foundation',label:'Different project'}];
  config.approaches=[
    {id:'current',projectId:'cox',kind:'approach',targetId:'goal',label:'Current route',role:'active'},
    {id:'book',projectId:'cox',kind:'approach',targetId:'goal',label:'Book route',role:'reference'},
    {id:'solo',projectId:'cox',kind:'approach',targetId:'single',label:'Only route'},
    {id:'shared',projectId:'cox',kind:'library',targetId:null,label:'Shared'},
    {id:'legacy',projectId:'cox',role:'alternative',label:'Legacy alternative'},
    {id:'foreign-one',projectId:'cox',kind:'approach',targetId:'foreign',label:'Foreign one'},
    {id:'foreign-two',projectId:'cox',kind:'approach',targetId:'foreign',label:'Foreign two'},
  ];
  const files=['current','book','solo','shared','legacy','foreign-one'].map(id=>{
    const row=file('XYin.PhD.Cox.'+id.replaceAll('-','_'));
    config.overrides[row.path]={projectId:'cox',approachId:id};return row;
  });
  const snapshot={files},view=MapModel.projectView(config,snapshot,{projectId:'cox',kind:'research'});
  assert.deepEqual(view.nodes.filter(n=>n.type==='approach').map(n=>n.approachId),['book','current']);
  assert.ok(view.nodes.filter(n=>n.type==='approach').every(n=>n.targetId==='goal'&&n.targetLabel==='The theorem'));
  assert.equal(view.nodes.filter(n=>n.type==='file').length,4);
  assert.deepEqual(view.nodes.flatMap(n=>n.files.map(f=>f.path)).sort(),files.map(f=>f.path).sort());
  const route=MapModel.projectView(config,snapshot,node(view,'approach:research:book').scope);
  assert.deepEqual(route.files.map(f=>f.path),[files[1].path]);
  assert.deepEqual(route.nodes.map(n=>n.type),['file']);
  assert.deepEqual(route.breadcrumbs.map(b=>b.label),['Repository map','Cox','Book route']);
  assert.deepEqual(route.parentScope,{projectId:'cox',kind:'research'});
  const reduced={...config,approaches:config.approaches.filter(row=>row.id!=='book')};
  const fallback=MapModel.projectView(reduced,snapshot,{projectId:'cox',kind:'research',approachId:'current'});
  assert.equal(fallback.scopeAdjusted,true);
  assert.deepEqual(fallback.scope,{projectId:'cox',kind:'research'});
  assert.equal(fallback.nodes.some(n=>n.type==='approach'),false);
});

test('independent comparison targets stay distinct and empty explicit alternatives remain navigable', () => {
  const config=fixture();
  config.targets=['a','b'].map(id=>({id,projectId:'cox',label:'Goal '+id}));
  config.approaches=['a','b'].flatMap(targetId=>['one','two'].map(suffix=>({
    id:targetId+suffix,projectId:'cox',targetId,kind:'approach',label:targetId+suffix,
  })));
  const source=file('XYin.PhD.Cox.Main');config.overrides[source.path]={projectId:'cox',approachId:'aone'};
  const view=MapModel.projectView(config,{files:[source]},{projectId:'cox',kind:'research'});
  assert.deepEqual(view.nodes.map(n=>n.targetId),['a','a','b','b']);
  assert.equal(view.nodes.filter(n=>n.files.length===0).length,3);
  const empty=MapModel.projectView(config,{files:[source]},node(view,'approach:research:btwo').scope);
  assert.equal(empty.valid,true);assert.deepEqual(empty.nodes,[]);assert.deepEqual(empty.files,[]);
});

test('multiple-Approach warnings propagate through every ancestor, including empty alternatives', () => {
  const config=fixture();
  config.projects.push({id:'api',label:'API',categoryId:'phd',parentId:'qexp'});
  config.targets=[{id:'goal',projectId:'api',label:'One common goal'}];
  config.approaches=['current','experiment'].map(id=>({id,projectId:'api',targetId:'goal',kind:'approach',label:id}));
  const snapshot={files:[]};
  const expected=[{projectId:'api',projectLabel:'API',targetId:'goal',targetLabel:'One common goal',
    approachIds:['current','experiment'],approachLabels:['current','experiment']}];
  const graph=MapModel.build(config,snapshot);
  assert.deepEqual(node(graph,'research:foundation').approachWarnings,expected);
  assert.deepEqual(node(graph,'research:cox').approachWarnings,[]);
  for(const projectId of ['foundation','qexp','api']){
    const view=MapModel.projectView(config,snapshot,{projectId,kind:'research'});
    assert.deepEqual(view.approachWarnings,expected,projectId+' scope');
    for(const child of view.nodes.filter(n=>n.type==='project')){
      assert.deepEqual(child.approachWarnings,expected,projectId+' child');
    }
  }
  const leaf=MapModel.projectView(config,snapshot,{projectId:'api',kind:'research'});
  assert.equal(leaf.nodes.length,2);
  assert.ok(leaf.nodes.every(n=>n.type==='approach'&&n.approachWarnings.length===0));
  const route=MapModel.projectView(config,snapshot,{projectId:'api',kind:'research',approachId:'current'});
  assert.deepEqual(route.approachWarnings,[],'one selected route is not a competing-routes warning');
});

test('single routes, support records and foreign targets never create multiple-Approach warnings', () => {
  const config=fixture();
  config.targets=[{id:'goal',projectId:'qexp',label:'Goal'},{id:'foreign',projectId:'cox',label:'Foreign'}];
  config.approaches=[
    {id:'only',projectId:'qexp',kind:'approach',targetId:'goal',label:'Only route'},
    {id:'shared',projectId:'qexp',kind:'library',targetId:'goal',label:'Shared'},
    {id:'bridge',projectId:'qexp',kind:'bridge',targetId:'goal',label:'Bridge'},
    {id:'legacy',projectId:'qexp',role:'alternative',targetId:'goal',label:'Legacy'},
    ...['one','two'].map(id=>({id,projectId:'qexp',kind:'approach',targetId:'foreign',label:id})),
    ...['bad-one','bad-two'].map(id=>({id,projectId:'qexp',kind:'approach',targetId:'missing',label:id})),
  ];
  const snapshot={files:[file('XYin.PhD.QExp.Main')]};
  assert.ok(MapModel.build(config,snapshot).nodes.every(n=>n.approachWarnings.length===0));
  const view=MapModel.projectView(config,snapshot,{projectId:'qexp',kind:'research'});
  assert.deepEqual(view.approachWarnings,[]);
  assert.equal(view.nodes.some(n=>n.type==='approach'),false);
});

test('import boundary warnings and comparison warnings remain independent at every project level', () => {
  const config=fixture();
  config.projects.push({id:'shared-child',label:'Shared child',categoryId:'formathlib',parentId:'analysis'});
  config.targets=[{id:'goal',projectId:'shared-child',label:'Goal'}];
  config.approaches=['one','two'].map(id=>({id,projectId:'shared-child',kind:'approach',targetId:'goal',label:id}));
  const first=file('XYin.ForMathlib.One',['XYin.PhD.QExp.Basic']),second=file('XYin.ForMathlib.Two');
  config.overrides[first.path]={projectId:'shared-child',approachId:'one'};
  config.overrides[second.path]={projectId:'shared-child',approachId:'two'};
  const violation={path:first.path,module:'XYin.PhD.QExp.Basic',line:1};
  const snapshot={files:[first,second,file('XYin.PhD.QExp.Basic')],forMathlibImportCheck:{violations:[violation]}};
  const world=node(MapModel.build(config,snapshot),'library:analysis');
  assert.deepEqual(world.warnings,[violation]);assert.equal(world.approachWarnings.length,1);
  const parent=MapModel.projectView(config,snapshot,{projectId:'analysis',kind:'library'});
  assert.deepEqual(parent.warnings,[violation]);assert.equal(parent.approachWarnings.length,1);
  assert.deepEqual(node(parent,'project:library:shared-child').warnings,[violation]);
  assert.equal(node(parent,'project:library:shared-child').approachWarnings.length,1);
  const leaf=MapModel.projectView(config,snapshot,{projectId:'shared-child',kind:'library'});
  assert.deepEqual(leaf.warnings,[violation]);assert.equal(leaf.approachWarnings.length,1);
  assert.deepEqual(node(leaf,'approach:library:one').warnings,[violation]);
  assert.deepEqual(node(leaf,'approach:library:two').warnings,[]);
  assert.deepEqual(MapModel.projectView(config,snapshot,{projectId:'shared-child',kind:'library',approachId:'one'}).warnings,[violation]);
  assert.deepEqual(MapModel.projectView(config,snapshot,{projectId:'shared-child',kind:'library',approachId:'two'}).warnings,[]);
});

test('comparison warnings follow physical ownership overrides while retaining empty configured layers', () => {
  const config=fixture();
  config.targets=[{id:'goal',projectId:'qexp',label:'Goal'}];
  config.approaches=['one','two'].map(id=>({id,projectId:'qexp',kind:'approach',targetId:'goal',label:id}));
  const shared=file('XYin.ForMathlib.Common');
  config.overrides[shared.path]={projectId:'qexp',approachId:null};
  const snapshot={files:[shared]},graph=MapModel.build(config,snapshot);
  assert.equal(node(graph,'research:foundation').approachWarnings.length,1,'configured research comparison stays visible');
  assert.equal(node(graph,'library:foundation').approachWarnings.length,1,'common files also expose the comparison in the physical layer');
  assert.deepEqual(node(graph,'library:analysis').approachWarnings,[],'manual ownership wins');
  for(const kind of ['library','research']){
    const parent=MapModel.projectView(config,snapshot,{projectId:'foundation',kind});
    assert.equal(parent.approachWarnings.length,1);
    assert.equal(node(parent,`project:${kind}:qexp`).approachWarnings.length,1);
  }
  const emptyLibrary=MapModel.projectView(config,{files:[]},{projectId:'qexp',kind:'library'});
  assert.deepEqual(emptyLibrary.approachWarnings,[],'unrepresented physical layer gets no inherited warning');
});

test('boundary project references carry the referenced project comparison and scope warnings stay local', () => {
  const config=fixture();
  config.targets=[{id:'goal',projectId:'cox',label:'Goal'}];
  config.approaches=['one','two'].map(id=>({id,projectId:'cox',kind:'approach',targetId:'goal',label:id}));
  const snapshot={files:[file('XYin.PhD.QExp.Main',['XYin.PhD.Cox.Helper']),file('XYin.PhD.Cox.Helper')]};
  const view=MapModel.projectView(config,snapshot,{projectId:'qexp',kind:'research'});
  assert.deepEqual(view.approachWarnings,[]);
  assert.equal(node(view,'boundary:research:cox').approachWarnings.length,1);
  const missing=MapModel.projectView(config,snapshot,{projectId:'deleted',kind:'research'});
  assert.deepEqual(missing.warnings,[]);assert.deepEqual(missing.approachWarnings,[]);
});

test('comparison warnings follow descendant physical files without inheriting empty child categories', () => {
  const config=fixture();
  config.projects.push({id:'support',label:'Support',categoryId:'formathlib',parentId:'qexp'});
  config.targets=[{id:'goal',projectId:'qexp',label:'Goal'}];
  config.approaches=['one','two'].map(id=>({id,projectId:'qexp',kind:'approach',targetId:'goal',label:id}));
  const source=file('XYin.ForMathlib.Support');
  config.overrides[source.path]={projectId:'support',approachId:null};
  const empty=MapModel.projectView(config,{files:[]},{projectId:'qexp',kind:'library'});
  assert.deepEqual(empty.approachWarnings,[],'an empty child category does not change its ancestors\' physical layers');
  const snapshot={files:[source]},graph=MapModel.build(config,snapshot);
  assert.equal(node(graph,'library:foundation').approachWarnings.length,1);
  assert.equal(node(graph,'research:foundation').approachWarnings.length,1,'configured research layer is retained');
  const root=MapModel.projectView(config,snapshot,{projectId:'foundation',kind:'library'});
  assert.equal(root.approachWarnings.length,1);
  assert.equal(node(root,'project:library:qexp').approachWarnings.length,1);
  const routes=MapModel.projectView(config,snapshot,{projectId:'qexp',kind:'library'});
  assert.equal(routes.nodes.filter(n=>n.type==='approach').length,2);
  assert.equal(routes.approachWarnings.length,1);
  assert.deepEqual(node(routes,'project:library:support').approachWarnings,[],'alerts propagate upwards, not down to support');
});

test('project projections preserve real internal, incoming and outgoing imports and scoped unresolved evidence', () => {
  const config=fixture();
  const shared=file('XYin.ForMathlib.Basic',['XYin.PhD.QExp.Main']);
  const helper=file('XYin.PhD.Cox.Helper');
  const inside=file('XYin.PhD.QExp.Main',['XYin.ForMathlib.Basic','XYin.PhD.Cox.Helper','Mathlib.Analysis.Basic','XYin.Missing']);
  const incoming=file('XYin.PhD.Cox.Main',['XYin.PhD.QExp.Main']);
  const irrelevant=file('XYin.PhD.Cox.Unrelated',['Mathlib.NothingHere']);
  const violation={path:shared.path,module:'XYin.PhD.QExp.Main',line:1};
  const snapshot={files:[shared,helper,inside,incoming,irrelevant],importResolution:{externalModules:[]},forMathlibImportCheck:{violations:[violation]}};
  const view=MapModel.projectView(config,snapshot,{projectId:'qexp',kind:'research'});
  const own='file:'+inside.path;
  assert.ok(edge(view,own,'boundary:library:analysis'));
  assert.equal(edge(view,'boundary:library:analysis',own).imports[0].warning,true);
  assert.ok(edge(view,'boundary:research:cox',own));
  assert.ok(edge(view,own,'boundary:research:cox'));
  assert.deepEqual(node(view,'boundary:mathlib').moduleNames,['Mathlib.Analysis.Basic']);
  assert.ok(view.nodes.filter(n=>n.boundary).every(n=>n.files.length===0));
  assert.deepEqual(node(view,'boundary:research:cox').referenceFiles.map(f=>f.path),[helper.path,incoming.path]);
  assert.deepEqual(node(view,'boundary:library:analysis').scope,{projectId:'analysis',kind:'library'});
  assert.equal(view.unresolvedImports.length,1);
  assert.equal(view.unresolvedImports[0].from,own);
  assert.equal(view.unresolvedImports[0].ownerProjectId,'qexp');
  assert.ok(view.edges.flatMap(e=>e.imports).every(i=>i.module!=='Mathlib.NothingHere'));
  shared.imports.push('XYin.Missing');
  const libraryView=MapModel.projectView(config,snapshot,{projectId:'analysis',kind:'library'});
  assert.deepEqual(node(libraryView,'file:'+shared.path).warnings,[violation]);
  assert.equal(libraryView.unresolvedImports[0].warning,true);
  assert.equal(libraryView.unresolvedImports[0].from,'file:'+shared.path);
});

test('unassigned boundary references cannot collide with a configured project named unassigned', () => {
  const config=fixture();
  config.projects.push({id:'unassigned',label:'Named project',categoryId:'phd',parentId:null});
  const assigned=file('XYin.Other'),loose=file('XYin.Loose');
  config.overrides[assigned.path]={projectId:'unassigned',approachId:null};
  const source=file('XYin.PhD.QExp.Main',['XYin.Other','XYin.Loose']);
  const view=MapModel.projectView(config,{files:[source,assigned,loose]},{projectId:'qexp',kind:'research'});
  const boundaries=view.nodes.filter(n=>n.boundary);
  assert.equal(boundaries.length,2);
  assert.equal(new Set(boundaries.map(n=>n.id)).size,2);
  assert.deepEqual(boundaries.find(n=>n.projectId==='unassigned').referenceFiles,[assigned]);
  assert.deepEqual(boundaries.find(n=>n.projectId===null).referenceFiles,[loose]);
});

test('approach maps keep other routes as boundary references without duplicating their files', () => {
  const config=fixture();
  config.targets=[{id:'goal',projectId:'cox',label:'Goal'}];
  config.approaches=['one','two'].map(id=>({id,projectId:'cox',targetId:'goal',kind:'approach',label:id}));
  const first=file('XYin.PhD.Cox.One',['XYin.PhD.Cox.Two']),second=file('XYin.PhD.Cox.Two');
  config.overrides[first.path]={projectId:'cox',approachId:'one'};
  config.overrides[second.path]={projectId:'cox',approachId:'two'};
  const view=MapModel.projectView(config,{files:[first,second]},{projectId:'cox',kind:'research',approachId:'one'});
  assert.deepEqual(view.files.map(f=>f.path),[first.path]);
  const boundary=node(view,'boundary:research:cox');
  assert.equal(boundary.label,'Elsewhere in Cox');
  assert.deepEqual(boundary.scope,{projectId:'cox',kind:'research'});
  assert.deepEqual(boundary.files,[]);
  assert.deepEqual(boundary.referenceFiles,[second]);
});

test('AINTLIB local aliases become file edges within the actual bridge project map', () => {
  const config=fixture(),prefix='XYin/PhD/ModularCurves/ModularPolynomialCurve/AINTLIBDrafts/';
  config.assignments.push({pattern:prefix+'**',projectId:'cox',approachId:null});
  const make=name=>({path:prefix+name+'.lean',module:(prefix+name).replaceAll('/','.'),imports:[]});
  const source=make('Main'),target=make('DVRPlace');
  source.importEntries=[{module:'AINTLIBDrafts.DVRPlace',line:8}];
  const view=MapModel.projectView(config,{files:[source,target]},{projectId:'cox',kind:'research'});
  const evidence=edge(view,'file:'+source.path,'file:'+target.path).imports[0];
  assert.equal(evidence.module,'AINTLIBDrafts.DVRPlace');assert.equal(evidence.line,8);
  assert.equal(evidence.resolution,'local-alias');assert.equal(evidence.targetPath,target.path);
  assert.equal(view.nodes.some(n=>n.boundary),false);
});

test('duplicate file basenames use distinct paths and stale approach scopes return to the project', () => {
  const config=fixture(),a=file('XYin.PhD.Cox.A.Basic'),b=file('XYin.PhD.Cox.B.Basic');
  const view=MapModel.projectView(config,{files:[a,b]},{projectId:'cox',kind:'research',approachId:'removed'});
  assert.equal(view.scopeAdjusted,true);
  assert.deepEqual(view.scope,{projectId:'cox',kind:'research'});
  assert.deepEqual(view.nodes.map(n=>n.label),['Basic.lean','Basic.lean']);
  assert.equal(new Set(view.nodes.map(n=>n.id)).size,2);
  const missing=MapModel.projectView(config,{files:[a,b]},{projectId:'removed',kind:'research'});
  assert.equal(missing.valid,false);assert.equal(missing.scope,null);
});

test('project views are deterministic, read-only, and partition current repository scopes exactly once', () => {
  const config=JSON.parse(fs.readFileSync(path.join(__dirname,'config.json'),'utf8'));
  const snapshot=JSON.parse(fs.readFileSync(path.join(__dirname,'snapshot.json'),'utf8'));
  const graph=MapModel.build(config,snapshot),before=JSON.stringify({config,snapshot,graph});
  for(const project of config.projects) for(const kind of ['library','research']){
    const view=MapModel.projectView(config,snapshot,{projectId:project.id,kind},graph);
    const paths=view.nodes.flatMap(n=>n.files.map(f=>f.path));
    assert.deepEqual(paths.sort(),view.files.map(f=>f.path).sort(),project.id);
    const expected=Model.projectFiles(config,snapshot,project.id)
      .filter(f=>/^XYin\/ForMathlib(?:\/|\.lean$)/.test(f.path)===(kind==='library')).map(f=>f.path).sort();
    assert.deepEqual(paths,expected,`${project.id} / ${kind}`);
    const ids=new Set(view.nodes.map(n=>n.id));
    assert.ok(view.edges.every(e=>ids.has(e.from)&&ids.has(e.to)));
  }
  assert.equal(JSON.stringify({config,snapshot,graph}),before);
  const scope={projectId:'cox-11-1',kind:'research'};
  const first=MapModel.projectView(config,snapshot,scope);
  const second=MapModel.projectView({...config,projects:[...config.projects].reverse(),approaches:[...config.approaches].reverse()},
    {...snapshot,files:[...snapshot.files].reverse()},scope);
  assert.deepEqual(first,second);
});
