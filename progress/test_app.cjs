'use strict';

// Exercise the actual app event handlers without a browser, network, or config writes.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const vm = require('node:vm');

const modelSource = fs.readFileSync(path.join(__dirname, 'web/model.js'), 'utf8');
const mapModelSource = fs.readFileSync(path.join(__dirname, 'web/map-model.js'), 'utf8');
const appSource = fs.readFileSync(path.join(__dirname, 'web/app.js'), 'utf8');

function memoryStorage(initial = []) {
  const values = new Map(initial);
  return {
    get length() { return values.size; },
    key(index) { return [...values.keys()][index] ?? null; },
    getItem(key) { return values.get(String(key)) ?? null; },
    setItem(key, value) { values.set(String(key), String(value)); },
    removeItem(key) { values.delete(String(key)); },
    clear() { values.clear(); },
    entries() { return [...values.entries()]; },
  };
}

function fixture() {
  const config = {
    schemaVersion: 1,
    categories: [{id: 'phd', label: 'PhD', description: ''}, {id: 'formathlib', label: 'ForMathlib', description: ''}],
    projects: [{id: 'project', categoryId: 'phd', parentId: null, label: 'Project', description: ''}],
    approaches: [], environments: [], assignments: [], overrides: {}, relations: [],
    migrations: [{
      id: 'migration', title: 'Migration', sourcePaths: [], targetPaths: [],
      stage: 'candidate', notes: '', consumerProjectIds: ['project'], adoptedProjectIds: [],
    }],
  };
  return {
    config,
    revision: 'revision-1',
    snapshot: {
      repoRoot: '/fixture', files: [], toolchain: 'fixture-toolchain', git: {},
      generatedAt: '2026-11-11T00:00:00Z', evidence: [], boards: [], warnings: [],
    },
  };
}

let harnessNumber = 0;
async function harness({state = fixture(), storage = memoryStorage(), session = memoryStorage(), hash = ''} = {}) {
  const documentEvents = new Map(), windowEvents = new Map(), requests = [], exports = [];
  const mapMounts = [], mapHost = {};
  const app = {innerHTML: ''};
  const toast = {textContent: '', classList: {add() {}, remove() {}}};
  const editorForm = {}, formError = {textContent:''};
  let dialogMarkup = '', dialogFields = new Map();
  const control = (tag, attributes, content = '') => {
    const field = {hidden:false}, values = {value:attributes.match(/\bvalue="([^"]*)"/)?.[1] || '', textContent:'', disabled:false, required:false, hidden:false, closest(){return field;}};
    let markup = '';
    Object.defineProperty(values,'innerHTML',{get(){return markup;},set(value){
      markup=value;
      if(tag==='select') {
        const entries=[...value.matchAll(/<option\b([^>]*)>/g)];
        const selected=entries.find(entry=>/\bselected\b/.test(entry[1]))||entries[0];
        values.value=selected?.[1].match(/\bvalue="([^"]*)"/)?.[1]||'';
      }
    }});
    values.innerHTML=content;
    return values;
  };
  const dialog = {open: false, showModal(){this.open=true;},close(){this.open=false;},
    get innerHTML(){return dialogMarkup;},
    set innerHTML(value){
      dialogMarkup=value;dialogFields=new Map();formError.textContent='';
      for(const entry of value.matchAll(/<(select|textarea|input|p)\b([^>]*)(?:>([\s\S]*?)<\/\1>|>)/g)) {
        const node=control(entry[1],entry[2],entry[3]||'');
        const name=entry[2].match(/\bname="([^"]*)"/)?.[1], id=entry[2].match(/\bid="([^"]*)"/)?.[1];
        if(name)dialogFields.set(`[name=${name}]`,node);
        if(id)dialogFields.set(`#${id}`,node);
      }
    },
    querySelector(selector){return selector==='form'?editorForm:selector==='#form-error'?formError:dialogFields.get(selector)||null;},
    querySelectorAll(){return [];}};
  const importer = {addEventListener() {}};
  const elements = {'#app': app, '#editor': dialog, '#toast': toast, '#config-import': importer, '#repository-map': mapHost};
  const document = {
    activeElement: null,
    querySelector(selector) { return elements[selector] ?? null; },
    addEventListener(name, callback) { documentEvents.set(name, callback); },
    createElement() { return {click() {}}; },
  };
  const number = ++harnessNumber;
  const context = {
    XYIN_DATA: structuredClone(state), console, structuredClone, document,
    location: {protocol: 'http:', hash},
    XYinMap: {mount(container, options) {
      assert.equal(container, mapHost);
      const record = {...options, config:structuredClone(options.config), snapshot:structuredClone(options.snapshot), disposed:false};
      mapMounts.push(record);
      return () => { record.disposed = true; };
    }},
    localStorage: storage, sessionStorage: session,
    crypto: {randomUUID() { return `session-${number}-1234-5678-000000000000`; }},
    setTimeout() {}, clearTimeout() {},
    URL: {createObjectURL() { return 'blob:fixture'; }, revokeObjectURL() {}},
    Blob: class { constructor(parts) { exports.push(JSON.parse(parts.join(''))); } },
    FormData: class {constructor(values){this.values=values;}get(key){return this.values[key]??null;}getAll(key){return this.values[key]??[];}},
    addEventListener(name, callback) { windowEvents.set(name, callback); },
    fetch(url, options = {}) {
      if (url === '/api/state') return Promise.resolve({ok: true, json: async () => structuredClone(state)});
      return new Promise(resolve => {
        const body = options.body ? JSON.parse(options.body) : null;
        requests.push({url, method: options.method, body, resolve});
      });
    },
  };
  context.window = context;
  context.globalThis = context;
  vm.createContext(context);
  vm.runInContext(modelSource, context);
  vm.runInContext(mapModelSource, context);
  await vm.runInContext(appSource, context);
  return {
    app, dialog, requests, storage, session, exports, windowEvents, mapMounts,
    click(action, fields = {}) {
      return documentEvents.get('click')({target: {closest() { return {dataset: {action, ...fields}}; }}});
    },
    async submit(values) {
      await editorForm.onsubmit({preventDefault(){},target:values});
      assert.equal(formError.textContent,'');
    },
    async submitError(values) {
      await editorForm.onsubmit({preventDefault(){},target:values});
      return formError.textContent;
    },
    setField(name,value) {
      const node=dialog.querySelector(`[name=${name}]`);node.value=value;node.onchange?.({target:node});
      return node;
    },
    stage(value) {
      documentEvents.get('change')({target: {
        value, dataset: {stage: 'migration'}, matches(selector) { return selector === '[data-stage]'; },
      }});
    },
    async exported() {
      await this.click('export');
      return exports.at(-1);
    },
    finishSave(request, revision) {
      request.resolve({ok: true, json: async () => ({
        config: structuredClone(request.body.config), snapshot: state.snapshot, revision,
      })});
    },
  };
}

test('navigation cannot release another event\'s pending save; later edits survive its response', async () => {
  const h = await harness();
  h.stage('switching');
  const firstSave = h.click('save');
  assert.equal(h.requests.length, 1);
  assert.equal(h.requests[0].body.config.migrations[0].stage, 'switching');

  await h.click('view', {id: 'migrations'});
  const saveButton = h.app.innerHTML.match(/<button\b[^>]*data-action="save"[^>]*>/)?.[0];
  assert.ok(saveButton?.includes('disabled'), 'navigation must leave the pending save disabled');
  await h.click('save');
  assert.equal(h.requests.length, 1, 'even dispatched directly, a second save must wait');

  h.stage('complete');
  assert.equal((await h.exported()).migrations[0].stage, 'complete');
  h.finishSave(h.requests[0], 'revision-2');
  await firstSave;
  assert.equal((await h.exported()).migrations[0].stage, 'complete', 'old response must not replace new edits');
  assert.match(h.app.innerHTML, /Unsaved changes/);
  assert.ok(h.storage.entries().some(([, raw]) => {
    const value = JSON.parse(raw);
    return value.baseRevision === 'revision-2' && value.config?.migrations[0].stage === 'complete';
  }), 'the remaining draft must be persisted against the newly saved revision');

  const secondSave = h.click('save');
  assert.equal(h.requests.length, 2);
  assert.equal(h.requests[1].body.baseRevision, 'revision-2');
  assert.equal(h.requests[1].body.config.migrations[0].stage, 'complete');
  h.finishSave(h.requests[1], 'revision-3');
  await secondSave;
  assert.equal((await h.exported()).migrations[0].stage, 'complete');
  assert.doesNotMatch(h.app.innerHTML, /Unsaved changes/);
});

test('a save conflict preserves the edited configuration and does not advance its revision', async () => {
  const h = await harness();
  h.stage('preparing');
  const save = h.click('save');
  h.requests[0].resolve({ok: false, status: 409, json: async () => ({error: 'Configuration changed'})});
  await save;
  assert.equal((await h.exported()).migrations[0].stage, 'preparing');
  assert.match(h.app.innerHTML, /The repository configuration and this draft need reconciling/);
  assert.match(h.app.innerHTML, /Unsaved changes/);
  assert.ok(h.storage.entries().some(([, raw]) => {
    const value = JSON.parse(raw);
    return value.baseRevision === 'revision-1' && value.config?.migrations[0].stage === 'preparing';
  }));
});

test('a stale own-session draft is archived and survives later editing and saving', async () => {
  const state = fixture();
  const oldConfig = structuredClone(state.config);
  oldConfig.categories[0].label = 'Unexported earlier work';
  oldConfig.migrations[0].stage = 'ready';
  const oldRaw = JSON.stringify({baseRevision: 'revision-0', config: oldConfig, at: '2026-11-10T00:00:00Z'});
  const session = memoryStorage([['xyin-progress-session', 'retained-session']]);
  const ownKey = 'xyin-progress-draft-v1:/fixture:retained-session';
  const storage = memoryStorage([[ownKey, oldRaw]]);
  const h = await harness({state, storage, session});

  assert.equal(storage.getItem(ownKey), null, 'the stale draft must leave the active key');
  const archived = storage.entries().find(([key, value]) => key.includes(':archive:') && value === oldRaw);
  assert.ok(archived, 'the exact stale draft must be retained in an independent archive');
  assert.match(h.app.innerHTML, /1 other or earlier draft is stored separately/);
  assert.equal((await h.exported()).categories[0].label, 'PhD', 'the old draft must not replace current configuration');

  h.stage('switching');
  assert.equal(storage.getItem(archived[0]), oldRaw, 'new edits must not replace the archive');
  const save = h.click('save');
  h.finishSave(h.requests[0], 'revision-2');
  await save;
  assert.equal(storage.getItem(ownKey), null, 'saving should clear only the current draft');
  assert.equal(storage.getItem(archived[0]), oldRaw, 'saving must preserve unexported historical work');
  await h.click('export-draft', {id: '0'});
  assert.equal(h.exports.at(-1).categories[0].label, 'Unexported earlier work');

  const nextState = {...state, config: h.requests[0].body.config, revision: 'revision-2'};
  const reopened = await harness({state: nextState, storage, session});
  assert.match(reopened.app.innerHTML, /1 other or earlier draft is stored separately/);
  await reopened.click('export-draft', {id: '0'});
  assert.equal(reopened.exports.at(-1).migrations[0].stage, 'ready');
});

test('different sessions retain independent drafts, and saving one leaves the other intact', async () => {
  const storage = memoryStorage();
  const aSession = memoryStorage([['xyin-progress-session', 'window-a']]);
  const bSession = memoryStorage([['xyin-progress-session', 'window-b']]);
  const a = await harness({storage, session: aSession});
  const b = await harness({storage, session: bSession});
  const aKey = 'xyin-progress-draft-v1:/fixture:window-a';
  const bKey = 'xyin-progress-draft-v1:/fixture:window-b';

  a.stage('preparing');
  b.stage('switching');
  assert.equal(JSON.parse(storage.getItem(aKey)).config.migrations[0].stage, 'preparing');
  assert.equal(JSON.parse(storage.getItem(bKey)).config.migrations[0].stage, 'switching');
  const bRaw = storage.getItem(bKey);
  const save = a.click('save');
  a.finishSave(a.requests[0], 'revision-2');
  await save;
  assert.equal(storage.getItem(aKey), null);
  assert.equal(storage.getItem(bKey), bRaw, 'saving A must not remove or overwrite B');
  assert.equal((await b.exported()).migrations[0].stage, 'switching');

  const nextState = {...fixture(), config: a.requests[0].body.config, revision: 'revision-2'};
  const reopened = await harness({state: nextState, storage, session: bSession});
  assert.match(reopened.app.innerHTML, /1 other or earlier draft is stored separately/);
  await reopened.click('export-draft', {id: '0'});
  assert.equal(reopened.exports.at(-1).migrations[0].stage, 'switching', 'B remains recoverable after server changes');
});

function discoveredState(base = fixture()) {
  const state = structuredClone(base);
  state.config.projects.push({id:'fm-topology',categoryId:'formathlib',parentId:null,label:'Topology',description:'Shared topology results.'});
  state.config.assignments.unshift({id:'fm-topology',pattern:'XYin/ForMathlib/Topology/**/*.lean',projectId:'fm-topology',approachId:null});
  state.config.discoveredForMathlibDirectories=['Topology'];
  state.revision='revision-discovered';
  state.discovery={projectsAdded:['fm-topology'],rulesAdded:['fm-topology'],directories:['Topology'],warnings:[]};
  return state;
}

test('map navigation uses the current draft and disposes handlers when leaving the page', async () => {
  const h = await harness();
  h.stage('preparing');
  const before = await h.exported();
  await h.click('view', {id:'map'});
  assert.match(h.app.innerHTML, /Repository map/);
  assert.match(h.app.innerHTML, /id="repository-map"/);
  assert.deepEqual(h.mapMounts.at(-1).config, before);
  assert.deepEqual(await h.exported(), before);
  const mounted = h.mapMounts.at(-1);
  mounted.onProject('project');
  assert.equal(mounted.disposed, true);
  assert.match(h.app.innerHTML, /File browser/);
  assert.deepEqual(await h.exported(), before);
});

test('the map deep link opens the page and its file links open existing details', async () => {
  const state = fixture(), path = 'XYin/Example.lean';
  state.snapshot.files = [{path, module:'XYin.Example', imports:['Mathlib'], lines:1, sha256:'fixture'}];
  const h = await harness({state, hash:'#map'});
  assert.equal(h.mapMounts.length, 1);
  h.mapMounts[0].onFile(path);
  assert.equal(h.dialog.open, true);
  assert.match(h.dialog.innerHTML, /XYin\/Example\.lean/);
  assert.match(h.dialog.innerHTML, /Mathlib/);
  assert.deepEqual(await h.exported(), state.config);
});

test('Refresh scan redraws the map with new imports while retaining manual edits', async () => {
  const h = await harness({hash:'#map'});
  h.stage('preparing');
  const oldMount = h.mapMounts.at(-1);
  const scan = h.click('refresh');
  const next = fixture();
  next.snapshot.files = [{path:'XYin/Example.lean', module:'XYin.Example', imports:['Mathlib.Analysis.Complex.Basic'], lines:1, sha256:'new'}];
  h.requests[0].resolve({ok:true, json:async()=>next});
  await scan;
  assert.equal(oldMount.disposed, true);
  const current = h.mapMounts.at(-1);
  assert.deepEqual(current.snapshot.files, next.snapshot.files);
  assert.equal(current.config.migrations[0].stage, 'preparing');
  assert.equal((await h.exported()).migrations[0].stage, 'preparing');
});

test('file details count scoped local bridge aliases without leaking into other environments', async () => {
  const state=fixture(),prefix='XYin/PhD/ModularCurves/ModularPolynomialCurve/AINTLIBDrafts/';
  const source=(name,imports)=>({path:prefix+name+'.lean',module:(prefix+name).replaceAll('/','.'),imports,lines:1,sha256:'fixture'});
  const target=source('Basic',[]),consumer=source('Main',['AINTLIBDrafts.Basic','«AINTLIBDrafts».Basic']);
  consumer.importEntries=[{module:'AINTLIBDrafts.Basic',line:1},{module:'«AINTLIBDrafts».Basic',line:2}];
  const outside={path:'XYin/Outside.lean',module:'XYin.Outside',imports:['AINTLIBDrafts.Basic'],lines:1,sha256:'fixture'};
  state.snapshot.files=[target,consumer,outside];
  const h=await harness({state,hash:'#map'});
  h.mapMounts[0].onFile(target.path);
  assert.match(h.dialog.innerHTML,/Direct consumers · 1/);
  assert.ok(h.dialog.innerHTML.includes(consumer.path));
  assert.ok(!h.dialog.innerHTML.includes(outside.path));
  assert.deepEqual(await h.exported(),state.config);
});

test('refresh preserves edits before and during discovery, and undo retains persisted additions', async () => {
  const h = await harness();
  h.stage('preparing');
  const refresh = h.click('refresh');
  assert.deepEqual(h.requests[0].body,{baseRevision:'revision-1'});
  await h.click('view',{id:'migrations'});
  await h.click('save');
  assert.equal(h.requests.length,1,'saving cannot race an in-flight discovery');
  h.stage('switching');
  h.requests[0].resolve({ok:true,json:async()=>discoveredState()});
  await refresh;
  let exported=await h.exported();
  assert.equal(exported.migrations[0].stage,'switching');
  assert.ok(exported.projects.some(p=>p.id==='fm-topology'));
  assert.match(h.app.innerHTML,/Added 1 project and 1 matching rule/);
  assert.match(h.app.innerHTML,/Your unsaved edits remain in the draft/);
  assert.ok(h.storage.entries().some(([,raw])=>{
    const d=JSON.parse(raw);return d.baseRevision==='revision-discovered'&&d.config.migrations[0].stage==='switching';
  }));
  await h.click('undo');
  exported=await h.exported();
  assert.equal(exported.migrations[0].stage,'preparing');
  assert.ok(exported.assignments.some(r=>r.id==='fm-topology'));
  await h.click('undo');
  exported=await h.exported();
  assert.equal(exported.migrations[0].stage,'candidate');
  assert.ok(exported.projects.some(p=>p.id==='fm-topology'));
  assert.doesNotMatch(h.app.innerHTML,/Unsaved changes/);
});

test('clean refresh adopts new defaults as saved configuration and repeated scans do not dirty it', async () => {
  const h = await harness();
  const state=discoveredState();
  const refresh=h.click('refresh');
  h.requests[0].resolve({ok:true,json:async()=>state});
  await refresh;
  assert.deepEqual(await h.exported(),state.config);
  assert.doesNotMatch(h.app.innerHTML,/Unsaved changes/);
  const again=h.click('refresh');
  assert.equal(h.requests[1].body.baseRevision,'revision-discovered');
  h.requests[1].resolve({ok:true,json:async()=>({...state,discovery:{projectsAdded:[],rulesAdded:[],directories:[],warnings:[]}})});
  await again;
  assert.deepEqual(await h.exported(),state.config);
  assert.doesNotMatch(h.app.innerHTML,/Unsaved changes/);
  h.stage('ready');
  const save=h.click('save');
  assert.equal(h.requests[2].body.baseRevision,'revision-discovered');
  assert.ok(h.requests[2].body.config.projects.some(p=>p.id==='fm-topology'));
  h.finishSave(h.requests[2],'revision-saved');
  await save;
});

test('refresh rejects unrelated remote changes without losing the draft or advancing its base', async () => {
  const h=await harness();
  h.stage('preparing');
  const before=await h.exported();
  const refresh=h.click('refresh');
  const state=discoveredState();
  state.config.projects[0].label='Changed by another window';
  h.requests[0].resolve({ok:true,json:async()=>state});
  await refresh;
  assert.deepEqual(await h.exported(),before);
  assert.match(h.app.innerHTML,/need reconciling/);
  assert.ok(h.storage.entries().some(([,raw])=>JSON.parse(raw).baseRevision==='revision-1'));
  const retry=h.click('refresh');
  assert.equal(h.requests[1].body.baseRevision,'revision-1');
  h.requests[1].resolve({ok:false,status:409,json:async()=>({error:'Configuration changed'})});
  await retry;
  assert.deepEqual(await h.exported(),before);
});

test('refresh can reuse a newly saved project even when older undo steps predate it', async () => {
  const h=await harness();
  await h.click('edit',{kind:'projects',category:'formathlib'});
  await h.submit({id:'fm-analysis',label:'My analysis',description:'Keep my name',categoryId:'formathlib',parentId:''});
  const save=h.click('save');
  h.finishSave(h.requests[0],'revision-project');
  await save;
  h.stage('preparing');
  const refresh=h.click('refresh');
  const remote=structuredClone(h.requests[0].body.config);
  remote.assignments.push({id:'fm-analysis',pattern:'XYin/ForMathlib/Analysis/**/*.lean',projectId:'fm-analysis',approachId:null});
  remote.discoveredForMathlibDirectories=['Analysis'];
  h.requests[1].resolve({ok:true,json:async()=>({config:remote,snapshot:fixture().snapshot,revision:'revision-rule',discovery:{projectsAdded:[],rulesAdded:['fm-analysis'],directories:['Analysis'],warnings:[]}})});
  await refresh;
  let exported=await h.exported();
  assert.equal(exported.migrations[0].stage,'preparing');
  assert.equal(exported.projects.find(p=>p.id==='fm-analysis').label,'My analysis');
  assert.ok(exported.assignments.some(r=>r.id==='fm-analysis'));
  assert.doesNotMatch(h.app.innerHTML,/need reconciling/);
  assert.match(h.app.innerHTML,/Some older undo steps were cleared/);
  await h.click('undo');
  exported=await h.exported();
  assert.equal(exported.migrations[0].stage,'candidate');
  assert.ok(exported.projects.some(p=>p.id==='fm-analysis'));
  assert.doesNotMatch(h.app.innerHTML,/Unsaved changes/);
  h.stage('ready');
  const nextSave=h.click('save');
  assert.equal(h.requests[2].body.baseRevision,'revision-rule');
  h.finishSave(h.requests[2],'revision-ready');
  await nextSave;
});

test('a project created while refresh is running is reused without duplicate labels or lost notes', async () => {
  const h=await harness();
  const refresh=h.click('refresh');
  await h.click('edit',{kind:'projects',category:'formathlib'});
  await h.submit({id:'my-topology',label:'Topology',description:'My unsaved notes',categoryId:'formathlib',parentId:''});
  const state=discoveredState();
  h.requests[0].resolve({ok:true,json:async()=>state});
  await refresh;
  const exported=await h.exported();
  const matches=exported.projects.filter(p=>p.label==='Topology');
  assert.equal(matches.length,1);
  assert.equal(matches[0].id,'my-topology');
  assert.equal(matches[0].description,'My unsaved notes');
  assert.equal(exported.assignments.find(r=>r.id==='fm-topology').projectId,'my-topology');
  assert.match(h.app.innerHTML,/Unsaved changes/);
  await h.click('undo');
  assert.deepEqual(await h.exported(),state.config);
  assert.doesNotMatch(h.app.innerHTML,/Unsaved changes/);
});

function semanticsState() {
  const state=fixture(), config=state.config;
  config.structureVersion=2;
  config.projects.push({id:'child',categoryId:'phd',parentId:'project',label:'Child project',description:''});
  config.projects.push({id:'ordinary',categoryId:'formathlib',parentId:null,label:'Ordinary library',description:''});
  config.environments=[{id:'env',label:'Local environment',toolchain:'fixture',note:''}];
  config.targets=[
    {id:'target',projectId:'project',label:'Main result',description:'The exact statement to compare.'},
    {id:'child-target',projectId:'child',label:'Related result',description:'A separate comparison scope.'},
  ];
  const group=(id,projectId,extra={})=>({id,projectId,label:id,description:`Notes for ${id}`,environmentId:'env',role:'active',entryModules:['XYin.Example'],...extra});
  config.approaches=[
    group('first-route','project',{kind:'approach',targetId:'target'}),
    group('second-route','project',{kind:'approach',targetId:'target',role:'alternative'}),
    group('child-route','child',{kind:'approach',targetId:'child-target'}),
    group('common-code','project',{kind:'support',role:'shared',targetId:null}),
    group('legacy-code','ordinary',{role:'shared'}),
  ];
  config.assignments=[
    {id:'all-files',pattern:'XYin/Example/**/*.lean',projectId:'project',approachId:null},
    {id:'route-rule',pattern:'XYin/Example/Route.lean',projectId:'project',approachId:'first-route'},
    {id:'support-rule',pattern:'XYin/Example/Support.lean',projectId:'project',approachId:'common-code'},
  ];
  config.overrides={'XYin/Example/Manual.lean':{projectId:'project',approachId:'first-route'}};
  state.snapshot.files=['Route','Support','Plain','Manual'].map(name=>({path:`XYin/Example/${name}.lean`,module:`XYin.Example.${name}`,imports:[],lines:3,sha256:'fixture'}));
  return state;
}

test('ordinary project views treat legacy groups neutrally and do not suggest competing approaches', async () => {
  const h=await harness({state:semanticsState()});
  assert.match(h.app.innerHTML,/data-action="project" data-id="ordinary"/);
  await h.click('project',{id:'ordinary'});
  assert.doesNotMatch(mainContent(h),/>Implementation and support</);
  assert.match(mainContent(h),/>Project implementation</);
  assert.doesNotMatch(mainContent(h),/>legacy-code</);
  assert.doesNotMatch(h.app.innerHTML,/Approaches to|No approaches|0 approaches|class="badge[^"]*">(?:Current|Alternative|Shared)</);
  assert.match(h.app.innerHTML,/New subproject/);
  assert.doesNotMatch(h.app.innerHTML,/No approach assigned/);
});

test('explicit targets isolate comparison cards and roll up only actual approaches', async () => {
  const h=await harness({state:semanticsState()});
  assert.match(h.app.innerHTML,/2 (?:recorded )?approaches/);
  assert.match(h.app.innerHTML,/2 approaches across 1 comparison target/);
  assert.doesNotMatch(h.app.innerHTML,/3 (?:recorded )?approaches/);
  await h.click('project',{id:'project'});
  const sections=[...h.app.innerHTML.matchAll(/<section class="panel (?:comparison-target|project-target)">([\s\S]*?)<\/section>/g)].map(row=>row[1]);
  assert.equal(sections.length,2);
  assert.match(sections[0],/Approaches to Main result/);
  assert.match(sections[0],/first-route/);
  assert.doesNotMatch(sections[0],/child-route|common-code/);
  assert.match(sections[1],/Related result/);
  assert.match(sections[1],/A separate comparison scope/);
  assert.doesNotMatch(sections[1],/Approaches to/);
  assert.doesNotMatch(sections[1],/first-route/);
  const support=h.app.innerHTML.match(/<h2>Implementation and support<\/h2>([\s\S]*?)<\/section>/)?.[1];
  assert.match(support,/common-code/);
  assert.doesNotMatch(support,/first-route|class="badge[^"]*">Shared</);
  const filter=h.app.innerHTML.match(/<select id="approach-filter"[^>]*>([\s\S]*?)<\/select>/)?.[1];
  assert.match(filter,/common-code/);
  assert.match(filter,/Common support/);
  assert.match(filter,/Child project/);
  assert.doesNotMatch(filter,/child-route ·|Approach to Related result/);
  assert.match(h.app.innerHTML,/>Project files</);
});

test('comparison target CRUD works when an older configuration has no targets field', async () => {
  const h=await harness();
  await h.click('view',{id:'settings'});
  assert.match(h.app.innerHTML,/>Comparison targets /);
  assert.match(h.app.innerHTML,/<details class="advanced-records"><summary>Advanced code records<\/summary>/);
  assert.match(h.app.innerHTML,/>Stored code records /);
  await h.click('edit',{kind:'targets',project:'project'});
  await h.submit({id:'new-target',projectId:'project',label:'Precise result',description:'Scope notes'});
  assert.deepEqual((await h.exported()).targets,[{id:'new-target',projectId:'project',label:'Precise result',description:'Scope notes'}]);
  await h.click('edit',{kind:'targets',id:'new-target'});
  await h.submit({id:'new-target',projectId:'project',label:'Renamed result',description:'Updated scope'});
  assert.equal((await h.exported()).targets[0].description,'Updated scope');
  await h.click('delete',{kind:'targets',id:'new-target'});
  await h.submit({});
  assert.deepEqual((await h.exported()).targets,[]);
});

test('purpose controls require a target for approaches and hide route roles for support records', async () => {
  const h=await harness({state:semanticsState()});
  await h.click('edit',{kind:'approaches',id:'common-code'});
  const target=h.dialog.querySelector('[name=targetId]'), role=h.dialog.querySelector('[name=role]');
  assert.equal(target.disabled,true);
  assert.equal(role.closest('.field').hidden,true);
  assert.doesNotMatch(role.innerHTML,/value="shared"/);
  h.setField('kind','approach');
  assert.equal(target.required,true);
  assert.equal(role.disabled,false);
  assert.equal(role.value,'active','a legacy shared role must become a valid route role');
  const values={id:'common-code',projectId:'project',label:'Common route',description:'Retained notes',environmentId:'env',kind:'approach',targetId:'',role:'active',entryModules:'XYin.Example\nXYin.Other'};
  assert.match(await h.submitError(values),/Choose a comparison target in the selected project/);
  assert.equal((await h.exported()).approaches.find(a=>a.id==='common-code').kind,'support');
  await h.submit({...values,targetId:'target'});
  const exported=await h.exported(), record=exported.approaches.find(a=>a.id==='common-code');
  assert.equal(record.kind,'approach');assert.equal(record.targetId,'target');assert.equal(record.role,'active');
  assert.equal(record.description,'Retained notes');assert.deepEqual(record.entryModules,['XYin.Example','XYin.Other']);
  assert.equal(exported.structureVersion,2);
});

test('moving an approach clears an incompatible target and atomically moves all file ownership', async () => {
  const state=semanticsState(), h=await harness({state});
  await h.click('edit',{kind:'approaches',id:'first-route'});
  h.setField('projectId','child');
  const target=h.dialog.querySelector('[name=targetId]');
  assert.equal(target.value,'');
  assert.doesNotMatch(target.innerHTML,/value="target"/);
  assert.match(target.innerHTML,/value="child-target"/);
  const values={id:'first-route',projectId:'child',label:'Moved route',description:'Move notes',environmentId:'env',kind:'approach',targetId:'target',role:'reference',entryModules:'XYin.Example'};
  assert.match(await h.submitError(values),/Choose a comparison target/);
  assert.deepEqual(await h.exported(),state.config,'invalid ownership must not partly move any assignments');
  await h.submit({...values,targetId:'child-target'});
  const moved=await h.exported();
  assert.equal(moved.approaches.find(a=>a.id==='first-route').projectId,'child');
  assert.equal(moved.assignments.find(r=>r.id==='route-rule').projectId,'child');
  assert.equal(moved.overrides['XYin/Example/Manual.lean'].projectId,'child');
  await h.click('undo');
  assert.deepEqual(await h.exported(),state.config);
});

test('targets in use cannot move projects and legacy alternative relationships show their scope warning', async () => {
  const state=semanticsState();
  state.config.relations=[{id:'legacy-relation',fromApproachId:'common-code',toApproachId:'child-route',kind:'alternative',note:'Historical comparison'}];
  const h=await harness({state});
  await h.click('edit',{kind:'targets',id:'target'});
  assert.match(await h.submitError({id:'target',projectId:'child',label:'Main result',description:'Scope'}),/Reassign their targets before moving/);
  assert.deepEqual(await h.exported(),state.config);
  await h.click('project',{id:'project'});
  assert.match(h.app.innerHTML,/Project relationships/);
  assert.match(h.app.innerHTML,/Recorded alternative · review scope/);
  assert.match(h.app.innerHTML,/does not connect two approaches to the same comparison target/);
  await h.click('edit',{kind:'relations',id:'legacy-relation'});
  const warning=h.dialog.querySelector('#relationship-scope-warning');
  assert.equal(warning.hidden,false);
  assert.match(h.dialog.querySelector('[name=fromApproachId]').innerHTML,/Common support/);
  h.setField('fromApproachId','first-route');h.setField('toApproachId','second-route');
  assert.equal(warning.hidden,true,'valid alternative approaches in one target do not need a warning');
});

function singleImplementationState() {
  const state=fixture(), config=state.config;
  config.projects.push(
    {id:'child',categoryId:'phd',parentId:'project',label:'My topic',description:'My topic notes'},
    {id:'external',categoryId:'formathlib',parentId:null,label:'External source',description:''},
  );
  config.environments=[{id:'env',label:'Research environment',toolchain:'fixture',note:''}];
  config.approaches=[
    {id:'single',projectId:'child',label:'My library copy',description:'My retained implementation notes',environmentId:'env',role:'shared',entryModules:['XYin.Topic.Core'],kind:'library',targetId:null},
    {id:'source',projectId:'external',label:'Original implementation',description:'Source notes',environmentId:'env',role:'active',entryModules:['XYin.Source'],kind:'implementation',targetId:null},
  ];
  config.assignments=[{id:'topic-rule',pattern:'XYin/Topic/**/*.lean',projectId:'child',approachId:'single'}];
  config.overrides={'XYin/Topic/Notes.lean':{projectId:'child',approachId:null}};
  config.relations=[{id:'copy-relation',fromApproachId:'source',toApproachId:'single',kind:'mirror',note:'Keep my relationship notes'}];
  state.snapshot.files=['Core','Notes'].map(name=>({path:`XYin/Topic/${name}.lean`,module:`XYin.Topic.${name}`,imports:[],lines:3,sha256:'fixture'}));
  return state;
}

function mainContent(h) {
  return h.app.innerHTML.match(/<main id="main">([\s\S]*?)<\/main>/)[1];
}

function supportContent(h) {
  return mainContent(h).match(/<h2>Implementation and support<\/h2>([\s\S]*?)<\/section>/)?.[1] || '';
}

function projectCardContent(h, projectId) {
  return [...mainContent(h).matchAll(/<article\b[^>]*>([\s\S]*?)<\/article>/g)]
    .map(match=>match[1]).find(markup=>markup.includes(`data-action="project" data-id="${projectId}"`));
}

function renderedText(markup) {
  return markup.replace(/<[^>]*>/g,' ').replace(/\s+/g,' ');
}

test('a sole implementation is presented as project properties across cards, details and relationships', async () => {
  const state=singleImplementationState(), h=await harness({state});
  await h.click('project',{id:'project'});
  const main=mainContent(h), card=projectCardContent(h,'child');
  assert.ok(card,'the child project remains navigable');
  for(const text of ['My topic','My topic notes','Research environment','Shared library code']) assert.ok(card.includes(text));
  assert.equal((card.match(/My topic notes/g)||[]).length,1,'one project introduction');
  assert.doesNotMatch(main,/My library copy|My retained implementation notes|Original implementation/,'legacy implementation names and introductions stay out of normal views');
  assert.match(card,/>2 files</,'project counts include files assigned without a record');
  assert.match(card,/data-action="edit" data-kind="projects" data-id="child"/);
  assert.match(card,/data-action="project-files" data-id="child"/);
  assert.doesNotMatch(card,/<button\b[^>]*>(?:(?!<\/button>)[\s\S])*<button\b/);
  assert.doesNotMatch(main,/>Implementation and support</);
  assert.match(main,/>Project relationships</);
  assert.match(main,/External source/);
  assert.match(main,/ForMathlib/);
  assert.match(main,/Keep my relationship notes/);
  assert.deepEqual(await h.exported(),state.config);

  await h.click('project-files',{id:'child'});
  const allProjectFiles=mainContent(h).match(/<tbody>([\s\S]*?)<\/tbody>/)[1];
  assert.match(allProjectFiles,/Core\.lean/);assert.match(allProjectFiles,/Notes\.lean/,'project files include individually assigned files without a code record');
  await h.click('filter-approach',{id:'single'});
  const recordFiles=mainContent(h).match(/<tbody>([\s\S]*?)<\/tbody>/)[1];
  assert.match(recordFiles,/Core\.lean/);assert.doesNotMatch(recordFiles,/Notes\.lean/,'specific record filters remain available for code groups and routes');
  await h.click('project-files',{id:'child'});
  assert.match(mainContent(h).match(/<tbody>([\s\S]*?)<\/tbody>/)[1],/Notes\.lean/,'project file navigation clears an earlier record filter');
  const details=mainContent(h);
  assert.match(details,/<h1>My topic<\/h1>/);
  assert.equal((details.match(/My topic notes/g)||[]).length,1);
  assert.match(details,/Research environment/);
  assert.doesNotMatch(details,/My library copy|My retained implementation notes|>Implementation and support</);
  await h.click('category',{id:'formathlib'});
  const categoryCard=projectCardContent(h,'external');
  assert.ok(categoryCard);assert.match(categoryCard,/Research environment/);
  assert.doesNotMatch(categoryCard,/Original implementation/);
  await h.click('view',{id:'overview'});
  const overviewCard=projectCardContent(h,'external');
  assert.ok(overviewCard);assert.match(overviewCard,/Source notes/,'blank project description uses one retained description as fallback');
  assert.doesNotMatch(overviewCard,/Original implementation/);
  await h.click('project-files',{id:'external'});
  assert.match(mainContent(h),/<h1>External source<\/h1>/,'View files from overview opens the owning project');
  assert.match(mainContent(h),/File browser/);
  assert.doesNotMatch(mainContent(h),/Your research, organised for reuse/);
  await h.click('view',{id:'settings'});
  const retained=mainContent(h).match(/<details class="advanced-records">([\s\S]*?)<\/details>/)?.[1];
  assert.ok(retained,'legacy records remain accessible in a collapsed advanced section');
  assert.match(retained,/My library copy/);assert.match(retained,/My retained implementation notes/);
  assert.deepEqual(await h.exported(),state.config,'all presentation changes preserve configuration exactly');
});

test('direct project ownership is preserved when a project has children or several code records', async () => {
  const state=singleImplementationState(), c=state.config;
  c.projects[0].description='Parent introduction';
  c.projects.push(
    {id:'multiple',categoryId:'phd',parentId:'project',label:'Several implementations',description:''},
    {id:'branch',categoryId:'phd',parentId:'project',label:'Nested topics',description:''},
    {id:'grandchild',categoryId:'phd',parentId:'branch',label:'Nested owner',description:''},
  );
  const extra=(id,projectId)=>({...c.approaches[0],id,projectId,label:id,description:`Scope for ${id}`});
  c.approaches.push(extra('parent-support','project'),extra('multiple-a','multiple'),extra('multiple-b','multiple'),extra('nested-code','grandchild'));
  const h=await harness({state});
  await h.click('project',{id:'project'});
  const main=mainContent(h), support=supportContent(h);
  assert.match(main,/Parent introduction/);
  assert.doesNotMatch(main,/>parent-support<|Scope for parent-support|>My library copy</);
  for(const id of ['multiple-a','multiple-b']) assert.match(support,new RegExp(`data-kind="approaches" data-id="${id}"`));
  assert.doesNotMatch(support,/data-kind="approaches" data-id="(?:single|parent-support)"/);
  assert.match(main,/Keep my relationship notes/);
  await h.click('project',{id:'branch'});
  const nested=projectCardContent(h,'grandchild');
  assert.ok(nested);assert.match(nested,/Scope for nested-code/);
  assert.doesNotMatch(nested,/>nested-code</);
  assert.doesNotMatch(mainContent(h),/>Implementation and support</);
  assert.deepEqual(await h.exported(),c);
});

test('lone routes and empty targets retain their scope without displaying approaches or pooling different targets', async () => {
  const state=singleImplementationState(), c=state.config;
  c.targets=[{id:'target',projectId:'child',label:'Precisely stated result',description:'Compare only this scope'}];
  c.approaches[0]={...c.approaches[0],kind:'approach',role:'reference',targetId:'target'};
  const h=await harness({state});
  await h.click('project',{id:'child'});
  assert.match(mainContent(h),/Precisely stated result/);
  assert.match(mainContent(h),/Compare only this scope/);
  assert.match(mainContent(h),/Project implementation/);
  assert.doesNotMatch(renderedText(mainContent(h)),/\bapproaches?\b/i);
  assert.doesNotMatch(mainContent(h),/My library copy|My retained implementation notes/);
  assert.deepEqual(await h.exported(),c);

  const emptyState=singleImplementationState();
  emptyState.config.targets=structuredClone(c.targets);
  const empty=await harness({state:emptyState});
  await empty.click('project',{id:'child'});
  assert.match(mainContent(empty),/Precisely stated result/);
  assert.match(mainContent(empty),/Compare only this scope/);
  assert.doesNotMatch(renderedText(mainContent(empty)),/\bapproaches?\b/i);
  assert.deepEqual(await empty.exported(),emptyState.config);

  const separate=structuredClone(state);
  separate.config.targets.push({id:'other-target',projectId:'child',label:'Another result',description:'Different scope'});
  separate.config.approaches.push({...separate.config.approaches[0],id:'other-route',label:'Other route',targetId:'other-target'});
  const pair=await harness({state:separate});
  await pair.click('project',{id:'child'});
  assert.match(mainContent(pair),/Precisely stated result/);assert.match(mainContent(pair),/Another result/);
  assert.doesNotMatch(renderedText(mainContent(pair)),/\bapproaches?\b/i,'two routes on distinct targets are not alternatives');
  assert.deepEqual(await pair.exported(),separate.config);
});

test('unified project editing changes only requested properties and preserves retained records and undo', async () => {
  const state=singleImplementationState(), c=state.config;
  c.environments.push({id:'other-env',label:'Other environment',toolchain:'fixture',note:''});
  const h=await harness({state});
  await h.click('edit',{kind:'projects',id:'child'});
  assert.equal(h.dialog.querySelector('[name=label]').value,'My topic');
  assert.equal(h.dialog.querySelector('[name=projectPurpose]').value,'library');
  assert.equal(h.dialog.querySelector('[name=projectEnvironmentId]').value,'env');
  assert.match(h.dialog.innerHTML,/My retained implementation notes/,'retained notes remain accessible in the editor');
  await h.submit({id:'child',label:'Updated topic',description:'My unified introduction',categoryId:'phd',parentId:'project',projectPurpose:'support',projectEnvironmentId:'other-env',projectEntryModules:'XYin.Topic.Core\nXYin.Topic.More'});
  const expected=structuredClone(c);
  Object.assign(expected.projects.find(p=>p.id==='child'),{label:'Updated topic',description:'My unified introduction'});
  Object.assign(expected.approaches[0],{kind:'support',environmentId:'other-env',entryModules:['XYin.Topic.Core','XYin.Topic.More']});
  assert.deepEqual(await h.exported(),expected,'legacy name, notes, role, assignments and relationships remain untouched');
  await h.click('undo');assert.deepEqual(await h.exported(),c);

  await h.click('edit',{kind:'projects',id:'external'});
  assert.match(h.dialog.innerHTML,/<textarea[^>]*name="description"[^>]*><\/textarea>/,'displayed fallback must not be written into a blank project description');
  await h.submit({id:'external',label:'External source',description:'',categoryId:'formathlib',parentId:''});
  assert.deepEqual(await h.exported(),c,'omitted properties preserve the record exactly');

  const lone=singleImplementationState();
  lone.config.targets=[{id:'target',projectId:'child',label:'Stored goal',description:'Stored scope'}];
  Object.assign(lone.config.approaches[0],{kind:'approach',targetId:'target',role:'reference'});
  const route=await harness({state:lone});
  await route.click('edit',{kind:'projects',id:'child'});
  await route.submit({id:'child',label:'My topic',description:'My topic notes',categoryId:'phd',parentId:'project',projectPurpose:'approach',projectEnvironmentId:'env',projectEntryModules:'XYin.Topic.Core'});
  assert.deepEqual(await route.exported(),lone.config,'neutral single-route presentation must preserve stored target and role');
});

test('approach presentation updates from two routes to one and back, with project-named relationship endpoints', async () => {
  const state=semanticsState(), h=await harness({state});
  await h.click('project',{id:'project'});
  assert.match(mainContent(h),/Approaches to Main result/);
  await h.click('delete',{kind:'approaches',id:'second-route'});await h.submit({});
  assert.doesNotMatch(renderedText(mainContent(h)),/\bapproaches?\b/i);
  assert.match(mainContent(h),/The exact statement to compare/);
  await h.click('view',{id:'overview'});
  assert.doesNotMatch(mainContent(h),/2 approaches across/);
  await h.click('undo');await h.click('project',{id:'project'});
  assert.match(mainContent(h),/Approaches to Main result/);
  assert.deepEqual(await h.exported(),state.config);

  const related=structuredClone(state);
  related.config.relations=[{id:'alternatives',fromApproachId:'first-route',toApproachId:'second-route',kind:'alternative',note:'Same target, distinct routes'}];
  const r=await harness({state:related});await r.click('project',{id:'project'});
  const relations=mainContent(r).match(/<h2>Project relationships<\/h2>([\s\S]*?)<\/section>/)[1];
  assert.equal((relations.match(/<strong>Project<\/strong>/g)||[]).length,2,'primary endpoints are project names');
  assert.match(relations,/first-route/);assert.match(relations,/second-route/,'secondary route names disambiguate endpoints within a project');
  assert.match(relations,/PhD/);
  assert.deepEqual(await r.exported(),related.config);
});

function labelledRegion(markup, tag, name) {
  return markup.match(new RegExp(`<${tag}\\b[^>]*aria-label="${name}"[^>]*>([\\s\\S]*?)<\\/${tag}>`))?.[1] || '';
}

function advancedSettings(markup) {
  const summary=markup.indexOf('<summary>Advanced settings</summary>');
  if(summary<0)return '';
  const start=markup.lastIndexOf('<details',summary);
  let depth=0;
  for(const match of markup.slice(start).matchAll(/<\/?details\b[^>]*>/g)) {
    depth+=match[0].startsWith('</')?-1:1;
    if(!depth)return markup.slice(start,start+match.index+match[0].length);
  }
  return '';
}

test('the shared library remains separate from research categories without rewriting custom configuration', async () => {
  const state=singleImplementationState(), c=state.config;
  c.categories.find(row=>row.id==='formathlib').label='My common results';
  c.categories.push({id:'personal',label:'Personal notes',description:'Keep my category'});
  c.projects.push({id:'personal-project',categoryId:'personal',parentId:null,label:'My notebook',description:'Keep my introduction'});
  const h=await harness({state});
  const libraryNav=labelledRegion(h.app.innerHTML,'nav','Shared library');
  const researchNav=labelledRegion(h.app.innerHTML,'nav','Research workspace');
  assert.match(libraryNav,/My common results/,'the stable library category keeps its user-chosen label');
  assert.match(libraryNav,/data-action="project" data-id="external"/);
  assert.doesNotMatch(libraryNav,/data-id="(?:project|personal-project)"/);
  assert.match(researchNav,/Personal notes/);assert.match(researchNav,/data-id="personal-project"/);
  assert.match(researchNav,/data-action="category" data-id="phd"/);
  assert.doesNotMatch(researchNav,/data-id="(?:formathlib|external)"/);
  const library=labelledRegion(mainContent(h),'section','Shared library');
  const research=labelledRegion(mainContent(h),'section','Research workspace');
  assert.match(library,/External source/);assert.doesNotMatch(library,/My notebook/);
  assert.match(research,/My notebook/);assert.match(research,/data-id="project"/);
  assert.doesNotMatch(research,/External source/);
  assert.deepEqual(await h.exported(),c,'display roles never rewrite categories or project ownership');

  const absent=structuredClone(state);
  absent.config.categories=absent.config.categories.filter(row=>row.id!=='formathlib');
  absent.config.projects.find(row=>row.id==='external').categoryId='personal';
  const noLibrary=await harness({state:absent});
  assert.match(labelledRegion(noLibrary.app.innerHTML,'nav','Research workspace'),/External source/);
  assert.match(labelledRegion(mainContent(noLibrary),'section','Research workspace'),/External source/);
  assert.doesNotMatch(labelledRegion(mainContent(noLibrary),'section','Shared library'),/data-action="project"/,'no project is inferred to be library code from its name or former role');
  assert.deepEqual(await noLibrary.exported(),absent.config);
});

test('project relationships identify both domains and preserve direction and notes for every pairing', async () => {
  const state=singleImplementationState(), c=state.config;
  c.categories.push({id:'personal',label:'Personal notes',description:''});
  c.projects.push(
    {id:'library-two',categoryId:'formathlib',parentId:null,label:'Second library topic',description:''},
    {id:'research-two',categoryId:'personal',parentId:null,label:'Notebook topic',description:''},
  );
  c.approaches.push(
    {...c.approaches[1],id:'library-code-two',projectId:'library-two'},
    {...c.approaches[0],id:'research-code-two',projectId:'research-two'},
  );
  const relation=(id,fromApproachId,toApproachId)=>({id,fromApproachId,toApproachId,kind:'mirror',note:`Preserve ${id} notes`});
  c.relations=[relation('library-to-research','source','single'),relation('research-to-library','single','source'),relation('within-library','source','library-code-two'),relation('within-research','single','research-code-two')];
  const h=await harness({state});await h.click('view',{id:'settings'});
  const relationships=mainContent(h).match(/<h2>Project relationships<\/h2>([\s\S]*?)<\/section>/)?.[1];
  assert.ok(relationships);assert.doesNotMatch(h.app.innerHTML,/Implementation relationships/);
  const rows=[...relationships.matchAll(/<div\b[^>]*data-relation-id="[^"]+"[^>]*>([\s\S]*?)(?=<div\b[^>]*data-relation-id=|$)/g)].map(match=>match[1]);
  const expectations=[
    ['library-to-research','External source','My topic',1,1],
    ['research-to-library','My topic','External source',1,1],
    ['within-library','External source','Second library topic',2,0],
    ['within-research','My topic','Notebook topic',0,2],
  ];
  for(const [id,from,to,libraries,research] of expectations) {
    const row=rows.find(markup=>markup.includes(`Preserve ${id} notes`));assert.ok(row,id);
    assert.ok(row.indexOf(`<strong>${from}</strong>`)<row.indexOf(`<strong>${to}</strong>`),`${id}: original direction remains unchanged`);
    assert.equal((renderedText(row).match(/Shared library/g)||[]).length,libraries,`${id}: explicit library labels`);
    assert.equal((renderedText(row).match(/Research workspace/g)||[]).length,research,`${id}: explicit research labels`);
    assert.match(row,/Mirror \/ port/);
  }
  assert.match(rows.find(row=>row.includes('within-research notes')),/Personal notes/);
  assert.match(rows.find(row=>row.includes('library-to-research notes')),/ForMathlib/);
  assert.match(rows.find(row=>row.includes('library-to-research notes')),/PhD/);
  await h.click('edit',{kind:'relations',id:'library-to-research'});
  assert.match(h.dialog.innerHTML,/>From project<\/label>/);assert.match(h.dialog.innerHTML,/>To project<\/label>/);
  assert.equal(h.dialog.querySelector('[name=fromApproachId]').value,'source');
  assert.equal(h.dialog.querySelector('[name=toApproachId]').value,'single');
  assert.deepEqual(await h.exported(),c,'domain labels do not normalise endpoints or rewrite relationship notes');
});

test('technical creation is retained inside advanced settings while project and approach actions stay available', async () => {
  const state=semanticsState(), h=await harness({state});
  await h.click('project',{id:'project'});
  const main=mainContent(h), advanced=advancedSettings(main), normal=main.replace(advanced,'');
  assert.ok(advanced);assert.doesNotMatch(advanced.match(/^<details[^>]*>/)[0],/\bopen\b/,'advanced settings start collapsed');
  assert.match(advanced,/data-action="edit" data-kind="approaches" data-project="project"[^>]*>Add code record/);
  assert.doesNotMatch(normal,/Add code record/);
  assert.match(normal,/Edit project/);assert.match(normal,/New subproject/);
  assert.match(normal,/Approaches to Main result/);assert.match(normal,/Add approach/);
  await h.click('edit',{kind:'approaches',project:'project'});
  assert.equal(h.dialog.querySelector('[name=projectId]').value,'project','the retained advanced entry creates a record in the selected project');
  await h.click('close');
  await h.click('category',{id:'formathlib'});
  const category=mainContent(h), categoryAdvanced=advancedSettings(category);
  assert.ok(categoryAdvanced);assert.match(categoryAdvanced,/data-kind="categories" data-id="formathlib"/);
  assert.doesNotMatch(category.replace(categoryAdvanced,''),/data-kind="categories"/);
  assert.match(category.replace(categoryAdvanced,''),/New project/);
  await h.click('view',{id:'settings'});
  const settings=mainContent(h), globalAdvanced=advancedSettings(settings);
  assert.match(globalAdvanced,/Stored code records/);assert.match(globalAdvanced,/Environments/);assert.match(globalAdvanced,/File matching rules/);
  assert.match(settings.replace(globalAdvanced,''),/Project relationships/);assert.match(settings.replace(globalAdvanced,''),/Comparison targets/);
  assert.deepEqual(await h.exported(),state.config,'opening advanced controls must retain all manual configuration');
});

test('matrix checks all research projects, hides the library and preserves manual migration records', async () => {
  const state=fixture();
  const ids=['shared','outside','mixed','undetected','unselected','library','library-child'];
  state.config.categories.find(category=>category.id==='formathlib').label='Reusable foundations';
  state.config.projects=ids.map(id=>({id,label:id,categoryId:id.startsWith('library')?'formathlib':'phd',parentId:id==='library-child'?'library':null,description:''}));
  const outside='XYin/PhD/HermiteNormalForm/ForMathlib/Basic.lean';
  const sharedOriginal='XYin/ForMathlib/Existing.lean';
  const sharedTarget='XYin/ForMathlib/Shared.lean';
  Object.assign(state.config.migrations[0],{
    sourcePaths:[outside,sharedOriginal],targetPaths:[sharedTarget],
    consumerProjectIds:ids.slice(0,4),adoptedProjectIds:['mixed','undetected'],notes:'Keep my manually recorded scope.',
  });
  const module=path=>path.replace(/\.lean$/,'').replaceAll('/','.');
  state.snapshot.files=[outside,sharedOriginal,sharedTarget].map(path=>({path,module:module(path),imports:[]}));
  const imports=[[sharedOriginal],[outside],[outside,sharedTarget],[],[sharedTarget],[sharedTarget],[sharedTarget]];
  ids.forEach((id,i)=>{
    const path=`XYin/PhD/${id}.lean`;
    state.snapshot.files.push({path,module:module(path),imports:imports[i].map(module)});
    state.config.overrides[path]={projectId:id,approachId:null};
  });
  const h=await harness({state});
  await h.click('view',{id:'matrix'});
  const html=mainContent(h), row=html.split('<tbody>')[1].split('</tr>')[0];
  assert.deepEqual([...row.matchAll(/<td class="matrix-cell ([^"]+)"/g)].map(match=>match[1]),
    ['adoption-shared','adoption-outside','adoption-mixed','adoption-none','adoption-shared']);
  assert.equal((row.match(/Manually confirmed/g)||[]).length,1,'a manual confirmation must not colour or annotate an empty cell');
  assert.match(row,/<td class="matrix-cell adoption-none"><span aria-label="No imports detected">—<\/span><\/td>/);
  assert.match(html,/Migration task/);assert.match(html,/Project/);
  const headers=html.split('<thead>')[1].split('</thead>')[0];
  assert.doesNotMatch(headers,/Shared library|Reusable foundations|library-child/);
  assert.match(headers,/unselected/);
  assert.match(row,/ForMathlib shared implementation/,'shared implementation files must remain available');
  assert.doesNotMatch(html,/not-in-scope|adoption-undetected|Grey means|Not included in this migration/);
  assert.doesNotMatch(html,/matrix-count|\d+ (?:implementation )?files?\b/);
  const originalGroup=row.split('<details class="matrix-implementation original">')[1].split('</details>')[0];
  const sharedGroup=row.split('<details class="matrix-implementation shared">')[1].split('</details>')[0];
  assert.match(originalGroup,/PhD\/HermiteNormalForm\/ForMathlib\/Basic\.lean/);
  assert.doesNotMatch(originalGroup,/ForMathlib\/Existing\.lean/);
  assert.match(sharedGroup,/ForMathlib\/Existing\.lean/);
  assert.deepEqual(await h.exported(),state.config);
});

test('matrix scans parent projects and children even when no consumers have been selected', async () => {
  const state=fixture();
  state.config.projects.push({id:'child',label:'Child',categoryId:'phd',parentId:'project',description:''});
  const shared='XYin/ForMathlib/Shared.lean', child='XYin/PhD/Child.lean';
  Object.assign(state.config.migrations[0],{targetPaths:[shared],consumerProjectIds:[],adoptedProjectIds:[]});
  state.config.overrides[child]={projectId:'child',approachId:null};
  state.snapshot.files=[
    {path:shared,module:'XYin.ForMathlib.Shared',imports:[]},
    {path:child,module:'XYin.PhD.Child',imports:['XYin.ForMathlib.Shared']},
  ];
  const h=await harness({state});
  await h.click('view',{id:'matrix'});
  const html=mainContent(h);
  assert.match(html,/Project \/ Child/);
  assert.equal((html.match(/class="matrix-cell adoption-shared"/g)||[]).length,2);
  assert.doesNotMatch(html,/select its consumer projects|Manage migration scope/);
  assert.deepEqual(await h.exported(),state.config);
});

function importBoundaryFixture() {
  const state=fixture();
  state.config.categories.find(category=>category.id==='formathlib').label='Reusable foundations';
  state.config.projects.push(
    {id:'library-root',label:'Shared analysis',categoryId:'formathlib',parentId:null,description:''},
    {id:'boundary-child',label:'Elliptic functions',categoryId:'formathlib',parentId:'library-root',description:''},
    {id:'boundary-sibling',label:'Other analysis',categoryId:'formathlib',parentId:'library-root',description:''},
  );
  const broken='XYin/ForMathlib/Analysis/Weierstrass/Example.lean';
  const clean='XYin/ForMathlib/Analysis/Other.lean';
  const unassigned='XYin/ForMathlib/Unassigned.lean';
  state.config.assignments.push({id:'analysis-default',pattern:'XYin/ForMathlib/Analysis/**/*.lean',projectId:'boundary-child',approachId:null});
  state.config.overrides[clean]={projectId:'boundary-sibling',approachId:null};
  state.snapshot.files=[
    {path:broken,imports:['Mathlib.Analysis.Complex.Basic','XYin.PhD.Original']},
    {path:clean,imports:['Mathlib.Analysis.Complex.Basic']},
    {path:unassigned,imports:['Outside.Unassigned']},
  ].map(file=>({...file,module:file.path.replace(/\.lean$/,'').replaceAll('/','.'),lines:20,sha256:'fixture-hash'}));
  state.snapshot.forMathlibImportCheck={checkedFiles:3,violations:[
    {path:broken,module:'XYin.PhD.Original',line:8},
    {path:unassigned,module:'Outside.Unassigned',line:3},
  ]};
  return {state,broken,clean,unassigned};
}

function dependencyWarningContent(h) {
  return mainContent(h).match(/<section\b[^>]*class="[^"]*\bdependency-warning\b[^"]*"[^>]*>([\s\S]*?)<\/section>/)?.[1] || '';
}

function fullProjectCardContent(h,id) {
  return [...mainContent(h).matchAll(/<article\b[^>]*>[\s\S]*?<\/article>/g)]
    .map(match=>match[0]).find(markup=>markup.includes(`data-action="project" data-id="${id}"`)) || '';
}

test('ForMathlib import warnings follow project ownership, roll up to ancestors and open file details', async () => {
  const {state,broken}=importBoundaryFixture();
  const h=await harness({state});
  assert.match(fullProjectCardContent(h,'library-root'),/has-import-warning/);
  assert.match(fullProjectCardContent(h,'library-root'),/Import warning/);
  await h.click('project',{id:'library-root'});
  assert.match(dependencyWarningContent(h),/XYin\/ForMathlib\/Analysis\/Weierstrass\/Example\.lean/);
  assert.doesNotMatch(dependencyWarningContent(h),/Outside\.Unassigned/);
  assert.match(fullProjectCardContent(h,'boundary-child'),/has-import-warning/);
  assert.doesNotMatch(fullProjectCardContent(h,'boundary-sibling'),/has-import-warning|Import warning/);

  await h.click('project',{id:'boundary-child'});
  const warning=dependencyWarningContent(h);
  assert.match(warning,/ForMathlib import warning/);
  assert.match(warning,/XYin\.PhD\.Original/);
  assert.match(warning,/Line 8/);
  assert.match(warning,/data-action="file"/);
  assert.ok(warning.includes(`data-id="${broken}"`));
  await h.click('file',{id:broken});
  assert.equal(h.dialog.open,true);
  assert.match(h.dialog.innerHTML,/XYin\/ForMathlib\/Analysis\/Weierstrass\/Example\.lean/);
  assert.match(h.dialog.innerHTML,/Direct imports/);
  assert.match(h.dialog.innerHTML,/XYin\.PhD\.Original/);
  await h.click('close');

  await h.click('project',{id:'boundary-sibling'});
  assert.equal(dependencyWarningContent(h),'');
  assert.match(mainContent(h),/No external imports found/);
  assert.deepEqual(await h.exported(),state.config);
});

test('ForMathlib category includes unassigned violations and manual reassignment changes their project owner', async () => {
  const {state,broken,unassigned}=importBoundaryFixture();
  const h=await harness({state});
  await h.click('category',{id:'formathlib'});
  assert.ok(dependencyWarningContent(h).includes(unassigned));
  assert.match(dependencyWarningContent(h),/Outside\.Unassigned/);
  assert.match(dependencyWarningContent(h),/Line 3/);
  assert.deepEqual(await h.exported(),state.config,'category inspection cannot create assignments');

  await h.click('assign',{id:broken});
  await h.submit({projectId:'project',approachId:''});
  await h.click('project',{id:'boundary-child'});
  assert.equal(dependencyWarningContent(h),'');
  await h.click('project',{id:'project'});
  assert.ok(dependencyWarningContent(h).includes(broken),'physical ForMathlib warning follows the current manual assignment even into a research project');
  assert.match(dependencyWarningContent(h),/XYin\.PhD\.Original/);
  const expected=structuredClone(state.config);
  expected.overrides[broken]={projectId:'project',approachId:null};
  assert.deepEqual(await h.exported(),expected);
});

test('older snapshots do not claim that the ForMathlib import check passed', async () => {
  const {state}=importBoundaryFixture();
  delete state.snapshot.forMathlibImportCheck;
  const h=await harness({state});
  await h.click('project',{id:'boundary-child'});
  assert.equal(dependencyWarningContent(h),'');
  assert.doesNotMatch(mainContent(h),/No external imports found|Import check passed/);
  assert.deepEqual(await h.exported(),state.config);
});

test('Refresh scan adds and clears ForMathlib import warnings while retaining unsaved edits', async () => {
  const {state,broken}=importBoundaryFixture();
  const warningState=structuredClone(state);
  state.snapshot.forMathlibImportCheck.violations=[];
  state.snapshot.files.forEach(file=>{file.imports=['Mathlib.Analysis.Complex.Basic'];});
  const h=await harness({state});
  await h.click('project',{id:'boundary-child'});
  assert.equal(dependencyWarningContent(h),'');
  assert.match(mainContent(h),/No external imports found/);
  h.stage('preparing');
  const scan=h.click('refresh');
  h.stage('switching');
  h.requests[0].resolve({ok:true,json:async()=>warningState});
  await scan;
  assert.ok(dependencyWarningContent(h).includes(broken));
  assert.match(dependencyWarningContent(h),/XYin\.PhD\.Original/);
  assert.match(mainContent(h),/Your unsaved edits remain in the draft/);
  const expected=structuredClone(state.config);expected.migrations[0].stage='switching';
  assert.deepEqual(await h.exported(),expected);

  const rescan=h.click('refresh');
  h.requests[1].resolve({ok:true,json:async()=>structuredClone(state)});
  await rescan;
  assert.equal(dependencyWarningContent(h),'');
  assert.match(mainContent(h),/No external imports found/);
  assert.deepEqual(await h.exported(),expected);
});
