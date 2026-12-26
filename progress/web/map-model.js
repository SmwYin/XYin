(function (root, factory) {
  'use strict';
  const model = typeof module === 'object' && module.exports ? require('./model.js') : root.XYinModel;
  const api = factory(model);
  if (typeof module === 'object' && module.exports) module.exports = api;
  else root.XYinMapModel = api;
})(typeof globalThis === 'object' ? globalThis : this, function (M) {
  'use strict';

  // Keep quoted Lean name components separate: «Mathlib.Foo» is not Mathlib.Foo.
  function components(moduleName) {
    const parts = [];
    let text = '', quoted = false;
    for (const character of String(moduleName)) {
      if (character === '«' && !quoted) quoted = true;
      else if (character === '»' && quoted) quoted = false;
      else if (character === '.' && !quoted) { parts.push(text); text = ''; }
      else text += character;
    }
    parts.push(text);
    return parts;
  }
  const moduleKey = name => JSON.stringify(components(name));
  const isMathlib = name => components(name)[0] === 'Mathlib';
  const isForMathlibModule = name => {
    const parts = components(name);
    return parts[0] === 'XYin' && parts[1] === 'ForMathlib';
  };
  const physicalKind = path => M.isForMathlibPath(path) ? 'library' : 'research';
  const compare = (a, b) => a < b ? -1 : a > b ? 1 : 0;
  // RunAINTLIBBridge.py copies these direct source files into a separate
  // AINTLIBDrafts library. This alias is valid only inside that environment.
  const draftDirectory = 'XYin/PhD/ModularCurves/ModularPolynomialCurve/AINTLIBDrafts/';
  const bridgeEvidence = 'XYin/PhD/ModularCurves/ModularPolynomialCurve/RunAINTLIBBridge.py';
  const isDraftSource = path => path.startsWith(draftDirectory) && !path.slice(draftDirectory.length).includes('/');
  const inScope = (path, prefix) => !prefix || path === prefix || path.startsWith(prefix.endsWith('/') ? prefix : `${prefix}/`);

  // A comparison belongs to its configured project even before either route has
  // files. Physical ownership can also expose that project in the other layer.
  function approachComparisons(config, snapshot) {
    const projects = new Map(config.projects.map(project => [project.id, project]));
    const targets = new Map((config.targets || []).map(target => [target.id, target]));
    const groups = new Map(), kinds = new Map();
    for (const project of config.projects) {
      kinds.set(project.id, new Set([project.categoryId === 'formathlib' ? 'library' : 'research']));
    }
    for (const file of snapshot.files) {
      let owner = projects.get(M.assignment(config, file.path).projectId);
      const visited = new Set();
      while (owner && !visited.has(owner.id)) {
        visited.add(owner.id);
        kinds.get(owner.id).add(physicalKind(file.path));
        owner = projects.get(owner.parentId);
      }
    }
    for (const record of config.approaches || []) {
      if (!M.isApproach(record) || !projects.has(record.projectId) ||
          targets.get(record.targetId)?.projectId !== record.projectId) continue;
      const key = JSON.stringify([record.projectId, record.targetId]);
      if (!groups.has(key)) groups.set(key, []);
      groups.get(key).push(record);
    }
    const comparisons = [...groups.values()].filter(records => records.length > 1).map(records => {
      records.sort((a, b) => compare(a.id, b.id));
      const project = projects.get(records[0].projectId), target = targets.get(records[0].targetId);
      return {records, warning: {projectId: project.id, projectLabel: project.label,
        targetId: target.id, targetLabel: target.label,
        approachIds: records.map(record => record.id), approachLabels: records.map(record => record.label)}};
    }).sort((a, b) => compare(a.warning.projectId, b.warning.projectId) || compare(a.warning.targetId, b.warning.targetId));
    return {
      routes: projectId => comparisons.filter(group => group.warning.projectId === projectId).flatMap(group => group.records),
      warnings: (projectId, kind) => {
        const ids = M.descendants(config, projectId);
        return comparisons.filter(group => ids.has(group.warning.projectId) && kinds.get(group.warning.projectId).has(kind))
          .map(group => group.warning);
      },
    };
  }

  function build(config, snapshot) {
    const projects = new Map(config.projects.map(project => [project.id, project]));
    const categories = new Map(config.categories.map(category => [category.id, category]));
    const nodes = new Map(), edges = new Map(), fileNodes = new Map(), unresolvedImports = [];
    const files = [...snapshot.files].sort((a, b) => compare(a.path, b.path));
    const comparisons = approachComparisons(config, snapshot);
    const byModule = new Map(files.map(file => [moduleKey(file.module), file]));
    const byPath = new Map(files.map(file => [file.path, file]));
    const localRoots = new Set(['XYin', 'XYinTest', 'AINTLIBDrafts', ...files.map(file => components(file.module)[0])]);
    const externalModules = new Map();
    for (const record of snapshot.importResolution?.externalModules || []) {
      if (!record || typeof record.module !== 'string' || typeof record.package !== 'string' ||
          (record.sourcePrefix != null && typeof record.sourcePrefix !== 'string') ||
          (record.sourcePath != null && typeof record.sourcePath !== 'string')) continue;
      const key = moduleKey(record.module);
      if (!externalModules.has(key)) externalModules.set(key, []);
      externalModules.get(key).push(record);
    }
    for (const records of externalModules.values()) records.sort((a,b) =>
      (b.sourcePrefix?.length || 0) - (a.sourcePrefix?.length || 0) || compare(JSON.stringify(a), JSON.stringify(b)));
    const violations = snapshot.forMathlibImportCheck?.violations || [];
    const violationsByFile = new Map();
    for (const violation of violations) {
      if (!violationsByFile.has(violation.path)) violationsByFile.set(violation.path, []);
      violationsByFile.get(violation.path).push(violation);
    }
    const categoryLabel = id => categories.get(id)?.label || 'Uncategorised';
    const projectRoot = project => {
      const seen = new Set();
      while (project?.parentId && projects.has(project.parentId) && !seen.has(project.id)) {
        seen.add(project.id); project = projects.get(project.parentId);
      }
      return project;
    };
    const addNode = properties => {
      if (!nodes.has(properties.id)) nodes.set(properties.id, {
        categoryId: null, categoryLabel: '', projectId: null, projectIds: [],
        files: [], warnings: [], approachWarnings: [], moduleNames: [], description: '', notes: [], ...properties,
      });
      return nodes.get(properties.id);
    };
    addNode({id: 'mathlib', kind: 'mathlib', label: 'Mathlib', categoryLabel: 'Upstream library',
      description: 'The mathematical library used by this repository. Routes show explicit imports from scanned files; Mathlib itself is not scanned.'});

    const projectNode = (project, kind) => {
      const expected = project.categoryId === 'formathlib' ? 'library' : 'research';
      return addNode({id: `${kind}:${project.id}`, kind, label: project.label,
        categoryId: project.categoryId, categoryLabel: categoryLabel(project.categoryId),
        projectId: project.id, projectIds: [...M.descendants(config, project.id)].sort(compare),
        approachWarnings: comparisons.warnings(project.id, kind),
        description: project.description || '',
        notes: kind === expected ? [] : [kind === 'library'
          ? `These files are physically in ForMathlib and are manually categorised under ${categoryLabel(project.categoryId)} / ${project.label}.`
          : `These files are physically outside ForMathlib and are manually categorised under ${categoryLabel(project.categoryId)} / ${project.label}.`],
      });
    };
    // Empty configured projects remain visible, but never acquire invented routes.
    for (const project of config.projects) {
      if (!project.parentId) projectNode(project, project.categoryId === 'formathlib' ? 'library' : 'research');
    }
    for (const category of config.categories) {
      if (category.id !== 'formathlib' && !config.projects.some(project => project.categoryId === category.id)) {
        addNode({id: `category:${category.id}`, kind: 'research', label: category.label,
          categoryId: category.id, categoryLabel: category.label, description: category.description || '',
          notes: ['No projects or scanned files are assigned to this category yet.']});
      }
    }

    for (const file of files) {
      const kind = physicalKind(file.path);
      const owner = M.assignment(config, file.path);
      const project = projectRoot(projects.get(owner.projectId));
      const node = project ? projectNode(project, kind) : addNode({
        id: `unassigned:${kind}`, kind,
        label: kind === 'library' ? 'Uncategorised ForMathlib' : 'Uncategorised files',
        categoryLabel: 'Uncategorised',
        description: 'Scanned files without a configured project assignment.',
      });
      node.files.push(file);
      node.warnings.push(...(violationsByFile.get(file.path) || []));
      fileNodes.set(file.path, node.id);
    }

    for (const file of files) {
      const from = fileNodes.get(file.path);
      const hasEntries = Array.isArray(file.importEntries);
      const entries = hasEntries ? [...file.importEntries] : [...new Set(file.imports)].map(module => ({module}));
      entries.sort((a, b) => compare(a.module, b.module) || (a.line || 0) - (b.line || 0));
      for (const entry of entries) {
        const scannedModule = entry.module;
        // The scanner preserves original spelling in boundary violations, while its
        // legacy imports list removes guillemets. Retain that evidence when present.
        const rawViolation = (violationsByFile.get(file.path) || []).find(violation =>
          violation.module === scannedModule || (!hasEntries && violation.module.replace(/[«»]/g, '') === scannedModule));
        const importedModule = rawViolation?.module || scannedModule;
        const parts = components(importedModule), warning = physicalKind(file.path) === 'library' &&
          (!isMathlib(importedModule) && !isForMathlibModule(importedModule));
        const line = entry.line || rawViolation?.line;
        let to, targetPath = null, resolution = {};
        let target = byModule.get(moduleKey(importedModule));
        const draftAlias = parts[0] === 'AINTLIBDrafts' && isDraftSource(file.path);
        if (!target && draftAlias && parts.length === 2 && !/[\\/]/.test(parts[1])) {
          target = byPath.get(draftDirectory + parts[1] + '.lean');
          if (target) resolution = {resolution: 'local-alias', environment: 'aintlib-bridge', evidencePath: bridgeEvidence};
        }
        const external = !localRoots.has(parts[0]) && (externalModules.get(moduleKey(importedModule)) || [])
          .find(record => (record.sourcePath == null || record.sourcePath === file.path) &&
            inScope(file.path, record.sourcePrefix) &&
            (record.environment !== 'aintlib-bridge' || isDraftSource(file.path)));
        if (isMathlib(importedModule)) {
          to = 'mathlib';
          nodes.get(to).moduleNames.push(importedModule);
        } else if (target) {
          targetPath = target.path; to = fileNodes.get(target.path);
        } else if (external) {
          to = 'external';
          addNode({id: to, kind: 'external', label: 'External dependencies', categoryLabel: 'Beyond this map',
            description: 'External modules identified from installed sources or recorded environment evidence. These references do not certify a current build.'})
            .moduleNames.push(importedModule);
          resolution = Object.fromEntries(['package', 'environment', 'evidencePath', 'evidenceKind']
            .filter(key => external[key] != null).map(key => [key, external[key]]));
        } else {
          const reason = draftAlias ? 'No matching direct AINTLIBDrafts source file was found in the current scan.'
            : parts[0] === 'AINTLIBDrafts' ? 'The AINTLIBDrafts module alias belongs to the separate bridge environment; this source is outside its scope.'
            : localRoots.has(parts[0]) ? 'No matching local module was found in the current scan.'
            : !snapshot.importResolution ? 'This snapshot has no external dependency evidence. Refresh scan to identify external modules.'
            : 'No matching local module or external dependency evidence was found for this source environment.';
          unresolvedImports.push({from, path: file.path, module: importedModule, targetPath: null, warning, reason,
            ...(line ? {line} : {})});
          continue;
        }
        const id = JSON.stringify([from, to]);
        if (!edges.has(id)) edges.set(id, {id, from, to, imports: []});
        edges.get(id).imports.push({path: file.path, module: importedModule, targetPath, warning,
          ...(line ? {line} : {}), ...resolution});
      }
    }
    const order = {mathlib: 0, library: 1, research: 2, external: 3};
    const sortedNodes = [...nodes.values()].sort((a, b) => order[a.kind] - order[b.kind] || compare(a.id, b.id));
    for (const node of sortedNodes) node.moduleNames = [...new Set(node.moduleNames)].sort(compare);
    return {nodes: sortedNodes, edges: [...edges.values()].sort((a, b) => compare(a.id, b.id)), unresolvedImports};
  }

  // Project maps project the already-resolved file evidence onto the configured
  // hierarchy. A physical layer remains fixed even when ownership is overridden.
  function projectView(config, snapshot, requestedScope, graph) {
    const projects = new Map(config.projects.map(project => [project.id, project]));
    const categories = new Map(config.categories.map(category => [category.id, category]));
    const project = projects.get(requestedScope?.projectId);
    const home = {label: 'Repository map', scope: null};
    if (!project) return {valid: false, scope: null, scopeAdjusted: true,
      title: 'Repository map', description: '', breadcrumbs: [home], parentScope: null,
      files: [], nodes: [], edges: [], unresolvedImports: [], warnings: [], approachWarnings: []};
    const records = config.approaches || [], targets = new Map((config.targets || []).map(target => [target.id, target]));
    const kind = ['library', 'research'].includes(requestedScope.kind) ? requestedScope.kind
      : project.categoryId === 'formathlib' ? 'library' : 'research';
    const comparisons = approachComparisons(config, snapshot);
    const approaches = comparisons.routes(project.id);
    const approach = approaches.find(record => record.id === requestedScope.approachId);
    const scope = {projectId: project.id, kind, ...(approach ? {approachId: approach.id} : {})};
    const scopeAdjusted = requestedScope.kind !== kind || (requestedScope.approachId || null) !== (approach?.id || null);
    const description = row => {
      const owned = records.filter(record => record.projectId === row.id);
      return row.description || (owned.length === 1 ? owned[0].description : '') || '';
    };
    const ancestors = [], visited = new Set();
    let ancestor = project;
    while (ancestor && !visited.has(ancestor.id)) {
      ancestors.unshift(ancestor); visited.add(ancestor.id); ancestor = projects.get(ancestor.parentId);
    }
    const breadcrumbs = [home, ...ancestors.map(row => ({label: row.label, scope: {projectId: row.id, kind}}))];
    if (approach) breadcrumbs.push({label: approach.label, scope: {...scope}});
    const parentScope = approach ? {projectId: project.id, kind}
      : projects.has(project.parentId) ? {projectId: project.parentId, kind} : null;
    const owners = new Map(snapshot.files.map(file => [file.path, M.assignment(config, file.path)]));
    const projectIds = M.descendants(config, project.id);
    const files = snapshot.files.filter(file => physicalKind(file.path) === kind &&
      projectIds.has(owners.get(file.path).projectId) && (!approach ||
        owners.get(file.path).projectId === project.id && owners.get(file.path).approachId === approach.id))
      .slice().sort((a,b) => compare(a.path,b.path));
    const inside = new Set(files.map(file => file.path)), byPath = new Map(snapshot.files.map(file => [file.path,file]));
    const nodes = new Map(), fileNodes = new Map(), edges = new Map();
    const warningsByPath = new Map();
    for (const warning of snapshot.forMathlibImportCheck?.violations || []) {
      if (!warningsByPath.has(warning.path)) warningsByPath.set(warning.path, []);
      warningsByPath.get(warning.path).push(warning);
    }
    const add = properties => {
      if (!nodes.has(properties.id)) nodes.set(properties.id, {
        files: [], referenceFiles: [], warnings: [], approachWarnings: [], notes: [], moduleNames: [], description: '',
        categoryId: null, categoryLabel: '', projectId: null, projectIds: [],
        boundary: false, scope: null, ...properties,
      });
      return nodes.get(properties.id);
    };
    const categoryLabel = id => categories.get(id)?.label || 'Uncategorised';
    const configuredProject = row => ({kind, label: row.label, description: description(row),
      categoryId: row.categoryId, categoryLabel: categoryLabel(row.categoryId),
      projectId: row.id, projectIds: [...M.descendants(config,row.id)].sort(compare),
      approachWarnings: comparisons.warnings(row.id, kind),
      scope: {projectId: row.id, kind},
      notes: (row.categoryId === 'formathlib' ? 'library' : 'research') === kind ? [] : [
        `These files are physically ${kind === 'library' ? 'in' : 'outside'} ForMathlib and are manually categorised under ${categoryLabel(row.categoryId)} / ${row.label}.`],
    });
    const childByOwner = new Map();
    if (!approach) {
      for (const child of config.projects.filter(row => row.parentId === project.id).sort((a,b) => compare(a.id,b.id))) {
        const childNode = add({id: `project:${kind}:${child.id}`, type: 'project', ...configuredProject(child)});
        for (const id of childNode.projectIds) childByOwner.set(id,childNode.id);
      }
      for (const record of approaches.slice().sort((a,b) => compare(a.targetId,b.targetId) || compare(a.id,b.id))) {
        add({id: `approach:${kind}:${record.id}`, type: 'approach', kind,
          label: record.label, description: record.description || '',
          projectId: project.id, projectIds: [project.id], approachId: record.id,
          targetId: record.targetId, targetLabel: targets.get(record.targetId).label,
          categoryId: project.categoryId, categoryLabel: categoryLabel(project.categoryId),
          scope: {projectId: project.id, kind, approachId: record.id},
          role: record.role, environmentId: record.environmentId,
        });
      }
    }
    for (const file of files) {
      const owner = owners.get(file.path);
      const groupedId = !approach && (childByOwner.get(owner.projectId) ||
        (approaches.some(record => record.id === owner.approachId) ? `approach:${kind}:${owner.approachId}` : null));
      const node = groupedId ? nodes.get(groupedId) : add({
        id: `file:${file.path}`, type: 'file', kind, label: file.path.split('/').pop(),
        filePath: file.path, module: file.module, projectId: owner.projectId,
        projectIds: [owner.projectId], categoryId: projects.get(owner.projectId)?.categoryId || null,
        categoryLabel: categoryLabel(projects.get(owner.projectId)?.categoryId),
      });
      node.files.push(file); node.warnings.push(...(warningsByPath.get(file.path) || []));
      fileNodes.set(file.path,node.id);
    }
    const base = graph || build(config,snapshot);
    const baseNodes = new Map(base.nodes.map(node => [node.id,node]));
    const boundaryForFile = path => {
      const file = byPath.get(path), owner = owners.get(path), outsideKind = physicalKind(path);
      const row = projects.get(owner?.projectId);
      const id = `boundary:${outsideKind}:${row?.id || '@unassigned'}`;
      const node = add({id, type: 'boundary', boundary: true, kind: outsideKind,
        label: row ? row.id === project.id && outsideKind === kind ? `Elsewhere in ${row.label}` : row.label
          : outsideKind === 'library' ? 'Uncategorised ForMathlib' : 'Uncategorised files',
        description: 'Referenced files outside the current map. Open their project to explore them.',
        projectId: row?.id || null, projectIds: row ? [row.id] : [],
        approachWarnings: row ? comparisons.warnings(row.id, outsideKind) : [],
        categoryId: row?.categoryId || null, categoryLabel: categoryLabel(row?.categoryId),
        scope: row ? {projectId: row.id, kind: outsideKind} : null,
      });
      if (file && !node.referenceFiles.some(item => item.path === path)) {
        node.referenceFiles.push(file); node.warnings.push(...(warningsByPath.get(path) || []));
      }
      return node.id;
    };
    const boundaryForLibrary = (baseId, entry) => {
      const original = baseNodes.get(baseId);
      const id = `boundary:${baseId}`;
      const node = add({id, type: 'boundary', boundary: true, kind: original?.kind || 'external',
        label: original?.label || 'External dependencies', categoryLabel: original?.categoryLabel || '',
        description: original?.description || '', originId: baseId,
      });
      node.moduleNames.push(entry.module);
      return node.id;
    };
    for (const route of base.edges) for (const entry of route.imports) {
      if (!inside.has(entry.path) && !inside.has(entry.targetPath)) continue;
      const from = fileNodes.get(entry.path) || boundaryForFile(entry.path);
      const to = fileNodes.get(entry.targetPath) || (entry.targetPath
        ? boundaryForFile(entry.targetPath) : boundaryForLibrary(route.to,entry));
      const id = JSON.stringify([from,to]);
      if (!edges.has(id)) edges.set(id,{id,from,to,imports:[]});
      edges.get(id).imports.push({...entry});
    }
    const order = {project:0, approach:1, file:2, boundary:3};
    const resultNodes = [...nodes.values()].sort((a,b) => order[a.type] - order[b.type] ||
      compare(a.targetId || '',b.targetId || '') || compare(a.id,b.id));
    for (const node of resultNodes) {
      node.moduleNames = [...new Set(node.moduleNames)].sort(compare);
      node.referenceFiles.sort((a,b) => compare(a.path,b.path));
    }
    const unresolvedImports = base.unresolvedImports.filter(entry => inside.has(entry.path)).map(entry => ({
      ...entry, from: fileNodes.get(entry.path), ownerProjectId: owners.get(entry.path).projectId,
    }));
    return {valid: true, scope, scopeAdjusted, title: approach?.label || project.label,
      description: approach ? approach.description || '' : description(project),
      breadcrumbs, parentScope, files, nodes: resultNodes,
      edges: [...edges.values()].sort((a,b) => compare(a.id,b.id)), unresolvedImports,
      warnings: files.flatMap(file => warningsByPath.get(file.path) || []),
      approachWarnings: approach ? [] : comparisons.warnings(project.id, kind)};
  }

  return {build, projectView};
});
