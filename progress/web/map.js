(function (root) {
  'use strict';

  // View state only. The map never writes project configuration or source files.
  const viewState = {scope: null, history: [], page: 0, query: '', selected: null, unresolved: false, zoom: 1, x: 0, y: 0, expanded: false};
  const W = 1460, H = 1080, CX = W / 2, CY = 525;
  const esc = value => String(value ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  const plural = (n, word) => `${n} ${n===1?word:word==='approach'?'approaches':word+'s'}`;
  const filename = path => String(path).split('/').pop();
  function historyControls(actionPrefix,atHome=false) {
    return `<nav class="map-history-controls" aria-label="Map history"><button type="button" data-${actionPrefix}-action="back" aria-label="Back to previous map" ${!viewState.history.length?'disabled':''}><span aria-hidden="true">←</span> Back</button><button type="button" data-${actionPrefix}-action="home" aria-label="Return to main map" ${atHome?'disabled':''}><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 11L12 3 21 11M6 9V21H18V9M10 21V14H14V21"/></svg>Main map</button></nav>`;
  }
  const warningShape = type => type === 'approaches'
    ? '<path d="M24 3L46 43H2Z" fill="#fff0bd" stroke="#aa7618" stroke-width="3" stroke-linejoin="round"/><path d="M24 16V28" stroke="#855b0b" stroke-width="4" stroke-linecap="round"/><circle cx="24" cy="35" r="2.5" fill="#855b0b"/>'
    : '<path d="M14 3H34L45 14V34L34 45H14L3 34V14Z" fill="#ffe8e2" stroke="#b54840" stroke-width="3"/><path d="M17 17L31 31M31 17L17 31" stroke="#a43631" stroke-width="4" stroke-linecap="round"/>';
  const warningIcon = type => `<svg class="map-warning-icon" viewBox="0 0 48 48" aria-hidden="true">${warningShape(type)}</svg>`;
  const warningSummary = node => [node.approachWarnings?.length ? 'Multiple approaches for the same goal in this project or its subprojects' : '',
    node.warnings?.length ? 'ForMathlib import warning' : ''].filter(Boolean).join(' · ');
  const warningClasses = node => `${node.warnings?.length ? ' has-warning' : ''}${node.approachWarnings?.length ? ' has-approach-warning' : ''}`;
  function warningMarkers(node, x, y) {
    const types = [node.warnings?.length ? 'imports' : '', node.approachWarnings?.length ? 'approaches' : ''].filter(Boolean);
    return types.map((type,i) => `<g class="map-node-warning map-node-warning-${type}" transform="translate(${x-i*52-24} ${y-24})" aria-hidden="true"><title>${type==='approaches'?'Multiple approaches for the same goal in this project or its subprojects':'ForMathlib import warning'}</title>${warningShape(type)}</g>`).join('');
  }
  function scopeAlertButtons(node) {
    return `<div class="map-scope-alerts">${node.approachWarnings?.length?`<button type="button" class="map-scope-alert map-approach-alert" data-map-action="project-details" title="View goals with multiple approaches in this project or its subprojects">${warningIcon('approaches')}Multiple approaches</button>`:''}${node.warnings?.length?`<button type="button" class="map-scope-alert map-import-alert" data-map-action="project-details" title="View files importing beyond Mathlib and ForMathlib">${warningIcon('imports')}ForMathlib import warning</button>`:''}</div>`;
  }
  function approachWarningDetails(node) {
    return node.approachWarnings?.length?`<section class="map-warning map-approach-warning"><strong>${warningIcon('approaches')}Multiple approaches</strong><p>These goals have more than one configured implementation route. Review and consolidate the routes before migration.</p>${node.approachWarnings.map(issue=>`<div><button type="button" class="map-warning-project" data-map-warning-project="${esc(issue.projectId)}">${esc(issue.projectLabel)} ↗</button><p>Goal: ${esc(issue.targetLabel)}</p><ul>${issue.approachLabels.map(label=>`<li>${esc(label)}</li>`).join('')}</ul></div>`).join('')}</section>`:'';
  }
  const hash = value => { let h = 2166136261; for (const c of value) h = Math.imul(h ^ c.charCodeAt(0), 16777619); return h >>> 0; };
  const random = value => { let s = hash(value); return () => { s = Math.imul(s ^ s >>> 15, 1 | s); s ^= s + Math.imul(s ^ s >>> 7, 61 | s); return ((s ^ s >>> 14) >>> 0) / 4294967296; }; };
  const palettes = {
    mathlib: {land:'#c9d6a0', light:'#e0e4b8', dark:'#a3b783', cliff:'#a8b6aa', shade:'#7f9d94', sand:'#f1e5c3', roof:'#6c8c78'},
    library: {land:'#b2cea1', light:'#d3dfb1', dark:'#8bb58f', cliff:'#a3b7aa', shade:'#769b92', sand:'#eee5c5', roof:'#628d7b'},
    research: {land:'#d9c796', light:'#eee0b0', dark:'#c0b183', cliff:'#b5b8a9', shade:'#8b9e96', sand:'#f4e7c3', roof:'#c4836d'},
    external: {land:'#d2d8cf', light:'#e5e8dc', dark:'#b6c2b7', cliff:'#b1c1b9', shade:'#8aa69f', sand:'#eee9d4', roof:'#85979a'},
  };

  function positions(nodes) {
    const result = new Map();
    const central = nodes.find(n => n.kind === 'mathlib');
    if (central) result.set(central.id, {x:CX, y:CY, r:216, ry:128, height:43});
    const library = nodes.filter(n => n.kind === 'library');
    const outer = nodes.filter(n => n.kind === 'research');
    library.forEach((node, i) => {
      const angle = -Math.PI * .75 + i * Math.PI * 2 / Math.max(1, library.length);
      const r = Math.max(62, Math.min(96, 390 / Math.max(3.5, library.length)));
      result.set(node.id, {x:CX + Math.cos(angle) * 354, y:CY + Math.sin(angle) * 235, r, ry:48, height:18});
    });
    outer.forEach((node, i) => {
      const angle = -Math.PI / 2 + i * Math.PI * 2 / Math.max(1, outer.length);
      const r = Math.max(58, Math.min(99, 595 / Math.max(5.5, outer.length)));
      result.set(node.id, {x:CX + Math.cos(angle) * 625, y:CY + Math.sin(angle) * 445, r, ry:r * .50, height:node.files.length ? 30 : 18});
    });
    // A gateway beyond the mapped sources is not a research island.
    nodes.filter(n => n.kind === 'external').forEach(node => {
      result.set(node.id, {x:137, y:728, r:30, ry:20, height:0});
    });
    return result;
  }

  function outline(r, ry, seed, n = 12) {
    const rand = random(seed);
    return Array.from({length:n}, (_, i) => {
      const a = i * Math.PI * 2 / n, variation = .84 + rand() * .19;
      return [Math.cos(a) * r * variation, Math.sin(a) * ry * variation];
    });
  }
  const points = (rows, offset = 0) => rows.map(([x,y]) => `${x.toFixed(1)},${(y + offset).toFixed(1)}`).join(' ');
  function harbourFoundations(nodes, coords) {
    return `<g class="map-harbour-foundations" aria-hidden="true">${nodes.filter(node=>node.kind==='library').map(node=>{
      const p=coords.get(node.id),dx=p.x-CX,dy=p.y-CY;
      const start=[CX+dx*.45,CY+dy*.45+20],end=[p.x,p.y+5];
      const d=`M${start[0]} ${start[1]}L${end[0]} ${end[1]}`;
      return `<path d="${d}" fill="none" stroke="#527f7b" stroke-width="54" opacity=".18" transform="translate(0 15)"/><path d="${d}" fill="none" stroke="#91a59a" stroke-width="49" transform="translate(0 7)"/><path d="${d}" fill="none" stroke="#d9dfca" stroke-width="49"/><path d="${d}" fill="none" stroke="#f3eed8" stroke-width="3"/>`;
    }).join('')}</g>`;
  }
  function tree(x, y, size, shade) {
    return `<g transform="translate(${x} ${y})"><ellipse cy="3" rx="${size * .46}" ry="${size * .2}" fill="#587d65" opacity=".13"/><path d="M0 2V${-size * .38}" stroke="#7f8b72" stroke-width="2"/><path d="M0 ${-size * 1.4}L${-size * .48} ${-size * .36}L0 0Z" fill="${shade}"/><path d="M0 ${-size * 1.4}L${size * .5} ${-size * .36}L0 0Z" fill="#93b28a"/></g>`;
  }
  function house(x, y, roof, scale = 1) {
    return `<g transform="translate(${x} ${y}) scale(${scale})"><path d="M-13 0L1-7 15 0 1 8Z" fill="#5c8274" opacity=".18"/><path d="M-10-18L1-23 1 5-10 0Z" fill="#fbf6dc"/><path d="M1-23L12-17 12 0 1 5Z" fill="#d8ddc7"/><path d="M-15-18L-4-33 6-28 1-11Z" fill="${roof}"/><path d="M-4-33L6-28 17-16 1-11Z" fill="${roof}" opacity=".82"/><path d="M-4-8L0-10 0 1-4 0Z" fill="#698d7b"/></g>`;
  }
  function lighthouse(x, y, roof, scale = 1) {
    return `<g transform="translate(${x} ${y}) scale(${scale})"><ellipse cy="5" rx="20" ry="8" fill="#5c8274" opacity=".15"/><path d="M-13 2L-9-45 0-50 0 8Z" fill="#fff9de"/><path d="M0-50L10-45 14 2 0 8Z" fill="#d9dfc6"/><path d="M-10-46L0-61 11-45 0-39Z" fill="${roof}"/><path d="M-9-31L0-35 10-30 0-24Z" fill="${roof}" opacity=".75"/><path d="M-4-15L0-17 0-5-4-3Z" fill="#729483"/></g>`;
  }
  function island(node, p) {
    const palette = palettes[node.kind] || palettes.research, vertices = outline(p.r, p.ry, node.id, node.kind==='mathlib'?16:node.kind==='research'?9:12);
    const rand = random(node.id + '-land');
    const facets = vertices.map((v, i) => {
      const next = vertices[(i + 1) % vertices.length];
      return (v[1] + next[1]) / 2 > -8 ? `<polygon points="${points([v,next,[next[0],next[1]+p.height],[v[0],v[1]+p.height]])}" fill="${i % 3 ? palette.cliff : palette.shade}"/>` : '';
    }).join('');
    const trees = Array.from({length:node.kind === 'mathlib' ? 14 : node.files.length ? 6 : 2}, (_, i) => {
      const x = (rand() - .5) * p.r * 1.35, y = (rand() - .5) * p.ry * .75 - 6;
      return tree(x.toFixed(1), y.toFixed(1), (11 + rand() * 8).toFixed(1), i % 2 ? '#72977a' : '#648a70');
    }).join('');
    const buildings = node.kind === 'mathlib'
      ? `<g transform="translate(2 -5)">${house(-56,11,palette.roof,1.35)}${house(44,9,palette.roof,1.35)}${house(-25,27,palette.roof,.95)}${lighthouse(0,-18,palette.roof,1.8)}</g>`
      : node.files.length ? `${house(18,9,palette.roof,.9)}${node.kind === 'library' ? lighthouse(-14,-6,palette.roof,.8) : house(-15,-3,palette.roof,1.04)}` : '';
    const titleY = p.ry + p.height + 27;
    const words = node.label.length > 22 ? node.label.split(' ') : [node.label];
    let lines = [''];
    words.forEach(word => { if ((lines.at(-1) + ' ' + word).trim().length > 23 && lines.at(-1)) lines.push(word); else lines[lines.length-1] = (lines.at(-1) + ' ' + word).trim(); });
    const sub = node.kind === 'mathlib' ? 'THE COMMON FOUNDATION' : node.kind === 'library' ? 'FORMATHLIB' : node.categoryLabel || 'RESEARCH';
    return `<g class="map-island map-island-${esc(node.kind)}${warningClasses(node)}${!node.files.length && node.kind !== 'mathlib' && node.kind !== 'external'?' is-empty':''}" data-map-island="${esc(node.id)}" transform="translate(${p.x.toFixed(1)} ${p.y.toFixed(1)})" role="button" tabindex="0" aria-label="${esc(node.label)} — ${esc(sub)}${warningSummary(node)?' · '+esc(warningSummary(node)):''}" aria-pressed="false">
      <title>${esc(node.label)} · ${esc(sub)}${warningSummary(node)?' · '+esc(warningSummary(node)):''}</title>
      <ellipse class="map-island-shadow" cy="${p.height+15}" rx="${p.r*1.08}" ry="${p.ry*.85}" fill="#417f80" opacity=".16" filter="url(#map-soft-shadow)"/>
      <polygon class="map-shore-water" points="${points(vertices.map(([x,y])=>[x*1.19,y*1.19]),p.height+7)}" fill="#b1e3d4" opacity=".68"/>
      <polygon class="map-shore-line" points="${points(vertices.map(([x,y])=>[x*1.16,y*1.16]),p.height+7)}" fill="none" stroke="#f4fff0" stroke-width="2" opacity=".7"/>
      <polygon points="${points(vertices.map(([x,y])=>[x*1.06,y*1.06]),p.height+3)}" fill="${palette.sand}"/>
      <polygon points="${points(vertices,p.height)}" fill="${palette.shade}"/>${facets}
      <polygon class="map-land-top" points="${points(vertices)}" fill="${palette.land}" stroke="${palette.light}" stroke-width="2"/>
      <polygon points="${points([vertices[Math.floor(vertices.length*.58)],vertices[Math.floor(vertices.length*.67)],vertices[Math.floor(vertices.length*.75)],[p.r*.2,p.ry*.2],[-p.r*.3,p.ry*.2]])}" fill="${palette.light}" opacity=".48"/>
      <path d="M${-p.r*.46} ${p.ry*.40}Q-8 ${p.ry*.66} ${p.r*.48} ${p.ry*.2}" fill="none" stroke="${palette.light}" stroke-width="3" opacity=".8"/>
      ${trees}${buildings}
      <polygon class="map-selection-shore" points="${points(vertices.map(([x,y])=>[x*1.21,y*1.21]),p.height+7)}" fill="none" stroke="white" stroke-width="3"/>
      <g class="map-node-label" transform="translate(0 ${titleY})">${lines.map((line,i)=>`<text class="map-island-name" text-anchor="middle" y="${i*24}">${esc(line)}</text>`).join('')}<text class="map-island-domain" text-anchor="middle" y="${lines.length*24-3}">${esc(sub)}</text></g>
      ${warningMarkers(node,p.r*.78,-p.ry-9)}
    </g>`;
  }

  function harbour(node,p) {
    const r=p.r;
    const deck=[[-r,-34],[r*.76,-34],[r,4],[r*.72,29],[-r*.79,29]];
    const piers=[-.58,0,.58].map((fraction,i)=>{
      const x=r*fraction,y=23,length=i===1?58:44;
      return `<path d="M${x-10} ${y}h20v${length}h-20Z" fill="#b2ac8c"/><path d="M${x-10} ${y+length}h20v7h-20Z" fill="#7b968b"/><path d="M${x-7} ${y+5}h14m-14 12h14m-14 12h14m-14 12h14" stroke="#e3dcc0" stroke-width="2"/><path d="M${x-12} ${y+length-4}v15m24-15v15" stroke="#688e84" stroke-width="4"/>`;
    }).join('');
    return `<g class="map-island map-harbour${warningClasses(node)}" data-map-island="${esc(node.id)}" transform="translate(${p.x} ${p.y})" role="button" tabindex="0" aria-label="${esc(node.label)} — ForMathlib harbour${warningSummary(node)?' · '+esc(warningSummary(node)):''}" aria-pressed="false">
      <title>${esc(node.label)} · ForMathlib harbour${warningSummary(node)?' · '+esc(warningSummary(node)):''}</title>
      <ellipse class="map-island-shadow" cy="31" rx="${r*1.2}" ry="62" fill="#417f80" opacity=".16" filter="url(#map-soft-shadow)"/>
      <path d="M${-r-15} 56q${r+15} 36 ${2*r+30} 0" fill="none" stroke="#def4e8" stroke-width="3" opacity=".65"/>
      ${piers}
      <polygon points="${points(deck,14)}" fill="#849f92"/>
      <polygon points="${points(deck)}" fill="#d7dfc3" stroke="#f2ecd4" stroke-width="3"/>
      <path d="M${-r*.71} 15H${r*.69}" stroke="#a7b99d" stroke-width="3"/>
      ${house(-r*.38,-8,'#557f70',1.15)}${house(r*.08,-12,'#557f70',1.15)}
      <g transform="translate(${r*.55} -2)"><path d="M0 0V-43H-30m30 0L-15-58-30-43m12 1v28" fill="none" stroke="#658879" stroke-width="4"/><path d="M-23-12h10l-5 7Z" fill="#d6be83"/></g>
      <path class="map-selection-shore" d="M${-r-7}-42H${r*.82}L${r+10} 4V87H${-r*.85}Z" fill="none" stroke="white" stroke-width="3"/>
      <g class="map-node-label" transform="translate(0 ${p.y<CY?-115:112})"><text class="map-island-name" text-anchor="middle">${esc(node.label)}</text><text class="map-island-domain" text-anchor="middle" y="22">FORMATHLIB HARBOUR</text></g>
      ${warningMarkers(node,r*.94,-63)}
    </g>`;
  }

  function beacon(node,p) {
    return `<g class="map-island map-beacon" data-map-island="${esc(node.id)}" transform="translate(${p.x} ${p.y})" role="button" tabindex="0" aria-label="${esc(node.label)} — Beyond the repository" aria-pressed="false">
      <title>${esc(node.label)} · Beyond the repository</title>
      <ellipse class="map-beacon-halo" cy="-15" rx="88" ry="72" fill="#ffffee" opacity=".18"/>
      <ellipse cy="11" rx="48" ry="15" fill="none" stroke="#eff9e9" stroke-width="2" opacity=".8"/>
      <ellipse cy="15" rx="63" ry="20" fill="none" stroke="#e0f3e8" stroke-width="2" opacity=".5"/>
      <path d="M-24 1L0-11 26 2 0 16Z" fill="#e9e5cd"/><path d="M-24 1V7L0 22V16Z" fill="#97aaa0"/><path d="M0 16L26 2V8L0 22Z" fill="#bbccc0"/>
      ${lighthouse(0,-4,'#537b79',1.05)}
      <circle cx="0" cy="-50" r="5" fill="#fff8c4"/>
      <path d="M13-48H35L29-39H13Z" fill="#e9eee1"/><path d="M13-52V-22" stroke="#63827c" stroke-width="2"/>
      <ellipse class="map-selection-shore" cy="6" rx="45" ry="24" fill="none" stroke="white" stroke-width="3"/>
      <g class="map-node-label" transform="translate(0 53)"><text class="map-island-name" text-anchor="middle">External</text><text class="map-island-name" text-anchor="middle" y="25">dependencies</text><text class="map-island-domain" text-anchor="middle" y="48">BEYOND THE REPOSITORY</text></g>
    </g>`;
  }

  function routePath(a, b) {
    const dx = b.x-a.x, dy = b.y-a.y, length = Math.hypot(dx,dy) || 1;
    const boundary = p => 1 / Math.sqrt((dx/length/p.r)**2 + (dy/length/(p.ry+p.height*.45))**2);
    const ra=boundary(a)*1.13, rb=boundary(b)*1.13;
    const start=[a.x+dx/length*ra,a.y+dy/length*ra+a.height*.4];
    const end=[b.x-dx/length*rb,b.y-dy/length*rb+b.height*.4];
    const bend=Math.min(90,length*.17);
    const mx=(start[0]+end[0])/2-dy/length*bend, my=(start[1]+end[1])/2+dx/length*bend;
    return `M${start[0].toFixed(1)} ${start[1].toFixed(1)}Q${mx.toFixed(1)} ${my.toFixed(1)} ${end[0].toFixed(1)} ${end[1].toFixed(1)}`;
  }

  let fogArtworkCache=null;
  const fogBitmapCache={ready:null,pending:null,density:0};
  // Touch devices and narrow windows avoid the high peak memory of SVG filter rasterisation.
  const compactFog=Boolean(root.matchMedia?.('(any-pointer: coarse), (max-width: 700px)').matches);
  let fogAssetPromise=null;
  const FOG_WIDTH=1600,FOG_HEIGHT=1000,FOG_PAD=64;
  const fogMotion=[null,{duration:124,delay:-37,dx:24,dy:11},{duration:157,delay:-93,dx:-18,dy:16}];

  function fogArtwork() {
    if(fogArtworkCache)return fogArtworkCache;
    // A viewport-filling field avoids a ring of repeated cloud motifs or empty corners.
    // Stable seeds keep the composition unchanged when navigating or refreshing.
    const clips=[];
    function cloudShape(rand,rx,ry) {
      const waves=3+Math.floor(rand()*5),phase=rand()*Math.PI*2,phase2=rand()*Math.PI*2;
      const contour=Array.from({length:48},(_,i)=>{
        const a=i*Math.PI*2/48,r=1+.13*Math.sin(waves*a+phase)+.07*Math.cos((waves+2)*a+phase2);
        return [Math.cos(a)*rx*r,Math.sin(a)*ry*r];
      });
      const pair=point=>point.map(value=>value.toFixed(1)).join(' ');
      const middle=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2];
      return `M${pair(middle(contour.at(-1),contour[0]))}${contour.map((point,i)=>`Q${pair(point)} ${pair(middle(point,contour[(i+1)%contour.length]))}`).join('')}Z`;
    }
    function sheet(seed,count,small) {
      const rand=random(seed),shadows=[],soft=[],defined=[];
      for(let i=0;i<count;i++) {
        const x=-240+rand()*2080,y=-220+rand()*1440;
        const rx=(small?85+rand()*135:210+rand()*220)*.8,ry=rx*(.38+rand()*.47);
        const tilt=-40+rand()*80,opacity=small?.28+rand()*.36:.78+rand()*.22;
        const path=cloudShape(rand,rx,ry),transform=`translate(${x.toFixed(1)} ${y.toFixed(1)}) rotate(${tilt.toFixed(1)})`;
        // Lighting has its own seed: the cloud shapes, placement and density stay fixed.
        const light=random(`${seed}-lighting-${i}`),crisp=light()>(small?.18:.52),clouds=crisp?defined:soft;
        shadows.push(`<g transform="${transform}"><path d="${path}" transform="translate(7 18)" fill="#b9ced8" opacity="${small?.06:crisp?.17:.10}"/></g>`);
        clouds.push(`<path d="${path}" transform="${transform}" fill="url(#map-fog-volume)" opacity="${opacity.toFixed(2)}"/>`);
        if(crisp) {
          const id=`map-fog-light-${small?'fine':'broad'}-${i}`;
          clips.push(`<clipPath id="${id}" clipPathUnits="userSpaceOnUse"><path d="${path}"/></clipPath>`);
          const shadeX=rx*(.12+light()*.30),shadeY=ry*(.12+light()*.24);
          const shadeRX=rx*(.65+light()*.32),shadeRY=ry*(.55+light()*.30);
          const lightX=-rx*(.08+light()*.30),lightY=-ry*(.08+light()*.30);
          const lightRX=rx*(.42+light()*.25),lightRY=ry*(.30+light()*.25);
          clouds.push(`<g transform="${transform}" opacity="${(opacity*(.65+light()*.3)).toFixed(2)}"><g clip-path="url(#${id})">
            <ellipse cx="${shadeX.toFixed(1)}" cy="${shadeY.toFixed(1)}" rx="${shadeRX.toFixed(1)}" ry="${shadeRY.toFixed(1)}" fill="url(#map-fog-local-shade)"/>
            <ellipse cx="${lightX.toFixed(1)}" cy="${lightY.toFixed(1)}" rx="${lightRX.toFixed(1)}" ry="${lightRY.toFixed(1)}" fill="url(#map-fog-local-light)"/>
          </g></g>`);
        }
        // Some banks merge into a smaller neighbour; others remain diffuse and open.
        if(!small&&rand()>.55) {
          const companion=cloudShape(rand,rx*(.32+rand()*.24),ry*(.45+rand()*.35));
          clouds.push(`<g transform="${transform}"><path d="${companion}" transform="translate(${(rx*(rand()-.5)).toFixed(1)} ${(-ry*.2).toFixed(1)})" fill="url(#map-fog-volume)" opacity=".72"/></g>`);
        }
      }
      return `<g filter="url(#map-fog-shade-softness)">${shadows.join('')}</g><g filter="url(#map-fog-bank-softness)">${soft.join('')}</g><g filter="url(#map-fog-detail-softness)">${defined.join('')}</g>`;
    }
    // Smaller banks overlap in greater numbers, preserving the overall cloud cover.
    const broad=sheet('xyin-broad-cloud-field',40,false),fine=sheet('xyin-fine-cloud-field',45,true);
    const defs=`<defs>
        <radialGradient id="map-fog-volume" cx="38%" cy="28%" r="74%"><stop offset="0" stop-color="#fff"/><stop offset=".5" stop-color="#fdfefe"/><stop offset=".83" stop-color="#f1f6f8"/><stop offset="1" stop-color="#e3edf2"/></radialGradient>
        <radialGradient id="map-fog-local-light" cx="42%" cy="35%" r="65%"><stop offset="0" stop-color="#fff" stop-opacity=".85"/><stop offset=".4" stop-color="#fff" stop-opacity=".38"/><stop offset="1" stop-color="#fff" stop-opacity="0"/></radialGradient>
        <radialGradient id="map-fog-local-shade" cx="57%" cy="60%" r="66%"><stop offset="0" stop-color="#a9bfce" stop-opacity=".28"/><stop offset=".45" stop-color="#b3c8d5" stop-opacity=".16"/><stop offset="1" stop-color="#c5d7e1" stop-opacity="0"/></radialGradient>
        <filter id="map-fog-bank-softness" x="-10%" y="-12%" width="120%" height="124%"><feGaussianBlur stdDeviation="9"/></filter>
        <filter id="map-fog-detail-softness" x="-10%" y="-12%" width="120%" height="124%"><feGaussianBlur stdDeviation="4.5"/></filter>
        <filter id="map-fog-shade-softness" x="-12%" y="-15%" width="124%" height="130%"><feGaussianBlur stdDeviation="16"/></filter>
        <filter id="map-fog-grain" x="0" y="0" width="100%" height="100%"><feTurbulence type="fractalNoise" baseFrequency=".008 .012" numOctaves="3" seed="19"/><feColorMatrix type="matrix" values=".16 0 0 0 .84 0 .10 0 0 .90 0 0 .06 0 .94 0 0 0 1 0"/></filter>
        ${clips.join('')}
      </defs>`;
    const base='<rect width="1600" height="1000" fill="#f7fafc"/><rect width="1600" height="1000" filter="url(#map-fog-grain)" opacity=".35"/>';
    return fogArtworkCache={defs,layers:[base,broad,fine]};
  }

  function fogField() {
    if(compactFog)return '<div class="map-fog-field" aria-hidden="true" data-fog-renderer="loading"></div>';
    const artwork=fogArtwork();
    const fallback=fogBitmapCache.ready?'':`<svg class="map-fog-fallback" viewBox="0 0 1600 1000" preserveAspectRatio="xMidYMid slice" focusable="false">${artwork.defs}${artwork.layers.map((layer,i)=>{
      const motion=fogMotion[i];
      return motion?`<g class="map-cloud-drift" style="--fog-duration:${motion.duration}s;--fog-delay:${motion.delay}s;--fog-dx:${motion.dx}px;--fog-dy:${motion.dy}px">${layer}</g>`:layer;
    }).join('')}</svg>`;
    return `<div class="map-fog-field" aria-hidden="true" data-fog-renderer="static-svg">${fallback}</div>`;
  }

  function rasteriseFogLayer(markup,defs,density) {
    const width=Math.round((FOG_WIDTH+FOG_PAD*2)*density),height=Math.round((FOG_HEIGHT+FOG_PAD*2)*density);
    const svg=`<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}" viewBox="${-FOG_PAD} ${-FOG_PAD} ${FOG_WIDTH+FOG_PAD*2} ${FOG_HEIGHT+FOG_PAD*2}">${defs}${markup}</svg>`;
    const url=URL.createObjectURL(new Blob([svg],{type:'image/svg+xml'}));
    return new Promise((resolve,reject)=>{
      const image=new Image();
      image.onload=()=>{
        try {
          const canvas=document.createElement('canvas');canvas.width=width;canvas.height=height;
          const context=canvas.getContext('2d');
          if(!context)throw new Error('Canvas rendering is unavailable');
          context.drawImage(image,0,0,width,height);resolve(canvas);
        } catch(error){reject(error);}
        finally {URL.revokeObjectURL(url);}
      };
      image.onerror=()=>{URL.revokeObjectURL(url);reject(new Error('Cloud image decoding failed'));};
      image.src=url;
    });
  }

  function loadFogAssets() {
    if(fogAssetPromise)return fogAssetPromise;
    fogAssetPromise=(async()=>{
      const assets=root.XYinFogAssets;
      if(!assets||assets.layers?.length!==3||assets.density!==.5)throw new Error('Cloud assets are unavailable');
      const images=[];
      // Decode sequentially and reuse the Images directly; no duplicate source canvases or filters.
      for(const src of assets.layers) {
        if(!src.startsWith('data:image/png;base64,'))throw new Error('Invalid cloud image');
        images.push(await new Promise((resolve,reject)=>{
          const image=new Image();
          image.onload=()=>{image.onload=image.onerror=null;resolve(image);};
          image.onerror=()=>{image.onload=image.onerror=null;reject(new Error('Cloud image decoding failed'));};
          image.src=src;
        }));
      }
      return {density:assets.density,canvases:images};
    })();
    return fogAssetPromise;
  }

  function fogBitmaps(density) {
    if(compactFog)return loadFogAssets();
    if(fogBitmapCache.ready?.density>=density)return Promise.resolve(fogBitmapCache.ready);
    fogBitmapCache.density=Math.max(fogBitmapCache.density,density);
    if(!fogBitmapCache.pending) {
      // One cache and one rendering job; larger views may upgrade it, never accumulate copies.
      fogBitmapCache.pending=(async()=>{
        const artwork=fogArtwork();
        while(!fogBitmapCache.ready||fogBitmapCache.ready.density<fogBitmapCache.density) {
          const target=fogBitmapCache.density;
          const canvases=await Promise.all(artwork.layers.map(layer=>rasteriseFogLayer(layer,artwork.defs,target)));
          fogBitmapCache.ready={density:target,canvases};
        }
        return fogBitmapCache.ready;
      })().finally(()=>{fogBitmapCache.pending=null;});
    }
    return fogBitmapCache.pending;
  }

  function fogView(width,height,dimensions,camera) {
    const cover=Math.max(width/FOG_WIDTH,height/FOG_HEIGHT);
    const chartScale=Math.min(width/dimensions.frameWidth,height/dimensions.frameHeight);
    const anchorX=width/2,anchorY=height/2+chartScale*(dimensions.cameraY-dimensions.chartHeight/2);
    const panX=chartScale*camera.x,panY=chartScale*camera.y,scale=cover*camera.zoom;
    return {cover,scale,anchorX,anchorY,panX,panY,
      x:panX+(1-camera.zoom)*anchorX+camera.zoom*(width-FOG_WIDTH*cover)/2,
      y:panY+(1-camera.zoom)*anchorY+camera.zoom*(height-FOG_HEIGHT*cover)/2,
      tileWidth:FOG_WIDTH*scale,tileHeight:FOG_HEIGHT*scale,padding:Math.ceil(32*scale)+2};
  }

  function fogDisplaySize(width,height,padding,pixelRatio,compact) {
    const bufferWidth=width+padding*2,bufferHeight=height+padding*2;
    const budget=compact?1000000:4000000;
    const density=Math.min(pixelRatio,compact?1:2,Math.sqrt(budget/(bufferWidth*bufferHeight)));
    // Round down so all three mobile layers stay within a combined three-million-pixel budget.
    return {bufferWidth,bufferHeight,pixelsX:Math.max(1,Math.floor(bufferWidth*density)),pixelsY:Math.max(1,Math.floor(bufferHeight*density))};
  }

  function mountFog(host,dimensions,initialCamera) {
    let disposed=false,frame=0,current=null,width=0,height=0;
    let camera={x:initialCamera.x,y:initialCamera.y,zoom:initialCamera.zoom};
    const displays=[];
    const started=performance.now();
    function paint() {
      if(disposed||!width||!height)return;
      const view=fogView(width,height,dimensions,camera);
      if(!current) {
        const fallback=host.querySelector('.map-fog-fallback');
        if(fallback){fallback.style.transformOrigin=`${view.anchorX}px ${view.anchorY}px`;fallback.style.transform=`translate(${view.panX}px,${view.panY}px) scale(${camera.zoom})`;}
        return;
      }
      const padding=view.padding;
      const {bufferWidth,bufferHeight,pixelsX,pixelsY}=fogDisplaySize(width,height,padding,root.devicePixelRatio||1,compactFog);
      const startColumn=Math.floor((-padding-view.x)/view.tileWidth),endColumn=Math.ceil((width+padding-view.x)/view.tileWidth);
      const startRow=Math.floor((-padding-view.y)/view.tileHeight),endRow=Math.ceil((height+padding-view.y)/view.tileHeight);
      displays.forEach(({canvas,context},i)=>{
        if(canvas.width!==pixelsX)canvas.width=pixelsX;
        if(canvas.height!==pixelsY)canvas.height=pixelsY;
        canvas.style.left=canvas.style.top=`${-padding}px`;
        canvas.style.width=`${bufferWidth}px`;canvas.style.height=`${bufferHeight}px`;
        const motion=fogMotion[i];
        if(motion){canvas.style.setProperty('--fog-dx',`${motion.dx*view.scale}px`);canvas.style.setProperty('--fog-dy',`${motion.dy*view.scale}px`);}
        context.setTransform(1,0,0,1,0,0);context.clearRect(0,0,pixelsX,pixelsY);
        context.setTransform(pixelsX/bufferWidth,0,0,pixelsY/bufferHeight,padding*pixelsX/bufferWidth,padding*pixelsY/bufferHeight);
        const source=current.canvases[i],d=current.density;
        // Reflected neighbours share identical edge pixels, extending the field without seams.
        for(let row=startRow;row<endRow;row++)for(let column=startColumn;column<endColumn;column++) {
          const flipX=column%2!==0,flipY=row%2!==0;
          context.save();
          context.translate(view.x+(column+(flipX?1:0))*view.tileWidth,view.y+(row+(flipY?1:0))*view.tileHeight);
          context.scale(flipX?-1:1,flipY?-1:1);
          context.drawImage(source,FOG_PAD*d,FOG_PAD*d,FOG_WIDTH*d,FOG_HEIGHT*d,0,0,view.tileWidth,view.tileHeight);
          context.restore();
        }
      });
    }
    function show(cache) {
      if(disposed||current===cache)return;
      if(!displays.length) {
        const layers=fogMotion.map(motion=>{
          const canvas=document.createElement('canvas'),context=canvas.getContext('2d');
          if(!context)throw new Error('Canvas rendering is unavailable');
          canvas.className=`map-fog-canvas${motion?' map-cloud-drift':''}`;
          if(motion){canvas.style.setProperty('--fog-duration',`${motion.duration}s`);canvas.style.setProperty('--fog-delay',`${motion.delay-(performance.now()-started)/1000}s`);}
          return {canvas,context};
        });
        displays.push(...layers);
      }
      current=cache;paint();
      if(!host.contains(displays[0].canvas))host.replaceChildren(...displays.map(layer=>layer.canvas));
      host.dataset.fogRenderer=compactFog?'pre-rendered':'raster';
    }
    function resize() {
      frame=0;if(disposed)return;
      const bounds=host.getBoundingClientRect();width=bounds.width;height=bounds.height;if(!width||!height)return;
      paint();
      // Half-step densities and a 2× ceiling bound memory, even on large Retina displays.
      const density=compactFog ? .5 : Math.min(2,Math.max(.5,Math.ceil(Math.max(width/FOG_WIDTH,height/FOG_HEIGHT)*(root.devicePixelRatio||1)*2)/2));
      if(!compactFog&&fogBitmapCache.ready)show(fogBitmapCache.ready);
      if(current?.density>=density)return;
      fogBitmaps(density).then(cache=>{if(!disposed&&(!current||cache.density>current.density))show(cache);}).catch(()=>{
        // Keep lightweight CSS haze on mobile, or the existing desktop fallback, if decoding fails.
      });
    }
    const schedule=()=>{if(!disposed&&!frame)frame=root.requestAnimationFrame(resize);};
    const observer=root.ResizeObserver?new root.ResizeObserver(schedule):null;
    if(observer)observer.observe(host);else root.addEventListener('resize',schedule);
    resize();
    return {
      updateCamera(next){camera={x:next.x,y:next.y,zoom:next.zoom};paint();},
      dispose(){disposed=true;observer?.disconnect();root.removeEventListener('resize',schedule);if(frame)root.cancelAnimationFrame(frame);displays.forEach(({canvas})=>{canvas.width=canvas.height=0;});},
    };
  }

  function coastalProfile(local,height) {
    // Gentle, repeatable swells extend outwards from a protected sea margin.
    // The whole coastline travels with the land when the map is panned or zoomed.
    const cy=local?height*.53:CY+15,rx=local?W*.52:775,ry=local?height*.57:555;
    const coast=Array.from({length:64},(_,i)=>{
      const angle=i*Math.PI*2/64,dx=Math.cos(angle)*rx,dy=Math.sin(angle)*ry;
      let swell=Math.max(1,1.065+.05*Math.sin(3*angle+.8)+.035*Math.sin(5*angle-1.1)+.025*Math.cos(9*angle+.4));
      // Leave feathering room at the world frame without cutting into the sea rim.
      if(!local)swell=Math.min(swell,806/Math.max(1,Math.abs(dx)),601/Math.max(1,Math.abs(dy)));
      return [CX+dx*swell,cy+dy*swell];
    });
    const midpoint=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2];
    const pair=p=>p.map(value=>value.toFixed(1)).join(' ');
    const start=midpoint(coast.at(-1),coast[0]);
    const path=`M${pair(start)}${coast.map((point,i)=>`Q${pair(point)} ${pair(midpoint(point,coast[(i+1)%coast.length]))}`).join('')}Z`;
    return {path,coast,cy};
  }

  function coastalWater(profile) {
    return `<path class="map-coastal-water" aria-hidden="true" pointer-events="none" d="${profile.path}" fill="url(#map-coastal-water)" filter="url(#map-coastal-softness)"/>`;
  }

  // Reading charts are landmarks, not project assignments or evidence of proof status.
  const plannedCharts=[
    {
      id:'monstrous-moonshine',label:'Monstrous moonshine',lines:['Monstrous','moonshine'],x:10,y:80,
      subtitle:'Follow the clues from the j-invariant to the Monster.',
      formula:'J(τ) = j(τ) − 744 = q⁻¹ + 196884q + 21493760q² + ⋯',
      destination:'Understand why the graded traces of the moonshine module are genus-zero modular functions.',
      note:'The repository supplies modular functions and q-expansions for this journey. These are starting materials, not a construction of the moonshine module.',
      waypoints:[
        {title:'The original conjectures',kind:'The first clue',mapLabel:'The first conjectures',mapReference:'Conway & Norton · 1979',
          text:'Start with the unexpected link between the coefficients of J and representations of the Monster.',
          authors:'J. H. Conway & S. P. Norton',work:'Monstrous Moonshine',citation:'Bulletin of the London Mathematical Society 11 (1979), 308–339.',
          url:'https://doi.org/10.1112/blms/11.3.308',link:'Original paper',
          files:[['XYin/PhD/ModularFunctions/JFunction/Coefficients.lean','The coefficients 196884 and 21493760']]},
        {title:'Construct the moonshine module',kind:'The hidden structure',mapLabel:'The moonshine module',mapReference:'Frenkel, Lepowsky & Meurman · 1988',
          text:'Read the vertex operator algebra construction of the graded module on which the Monster acts.',
          authors:'I. Frenkel, J. Lepowsky & A. Meurman',work:'Vertex Operator Algebras and the Monster',citation:'Academic Press, Pure and Applied Mathematics 134 (1988).',
          url:'https://lup.lub.lu.se/record/637991',link:'Book record · author’s institution',
          files:[]},
        {title:'Reach the genus-zero theorem',kind:'The destination',mapLabel:'The genus-zero theorem',mapReference:'Borcherds · 1992',
          text:'Theorem 1.1 is the destination. Read §§3–5 for the background and §§6–9 for the proof route through the Monster Lie algebra.',
          authors:'R. E. Borcherds',work:'Monstrous moonshine and monstrous Lie superalgebras',citation:'Inventiones mathematicae 109 (1992), 405–444.',
          url:'https://math.berkeley.edu/~reb/papers/monster/monster.pdf',link:'Author’s paper · PDF',
          files:[]},
      ],
      supplies:[['XYin/ForMathlib/NumberTheory/ModularFunctions/JFunction/QExpansion.lean','Integral Laurent q-expansion of j'],['XYin/ForMathlib/NumberTheory/ModularFunctions/JFunction/ModularFunction.lean','The j-invariant as a modular function']],
    },
    {
      id:'cox-11-1-ii',label:'Cox 11.1(ii)',lines:['Cox 11.1(ii)'],x:1450,y:80,
      subtitle:'Trace the passage from a lattice invariant to a ring class field.',
      formula:'K(j(𝔞)) = L𝒪',
      destination:'For an order 𝒪 in an imaginary quadratic field K and a proper fractional 𝒪-ideal 𝔞, identify K(j(𝔞)) with the ring class field L𝒪.',
      note:'Existing repository material includes theorem_11_1_ii in Main.lean. This island remains a planning landmark; the reading chart does not assess proof or build status.',
      bibliography:{authors:'David A. Cox',work:'Primes of the Form x² + ny²: Fermat, Class Field Theory, and Complex Multiplication',url:'https://dacox.people.amherst.edu/primes.html',
        note:'Section and theorem anchors follow the repository’s reference notes. Their scan does not identify an edition: p. 220 is the statement; pp. 238–239 are the proof of part (ii).'},
      waypoints:[
        {title:'Orders, ideals and ring class fields',kind:'Gather the provisions',mapLabel:'Orders & ring class fields',mapReference:'Cox · §§7, 9 & 11',
          text:'Establish the ideal-class description, the independently defined ring class field and the lattice background.',
          citation:'Cox §7, especially Proposition 7.22; Lemma 9.3; Lemma 11.26 and Corollary 11.27.',
          files:[['XYin/PhD/Cox/Theorem11_1/ClassField.lean','Ring class field definitions'],['XYin/PhD/Cox/LatticeJ.lean','Ideals, lattices and j']]},
        {title:'Modular equations and Frobenius',kind:'Cross the strait',mapLabel:'Modular equations',mapReference:'Cox · Theorems 11.18 & 11.23',
          text:'Follow the characteristic-p calculation and the modular equations that control splitting of primes.',
          citation:'Cox Theorem 11.18(v), Theorem 11.23 and equations (11.29)–(11.30).',
          files:[['XYin/PhD/Cox/KroneckerFrobenius.lean','Kronecker congruence'],['XYin/PhD/Cox/Theorem11_1/Reduction.lean','Reduction in characteristic p']]},
        {title:'Identify the ring class field',kind:'The destination',mapLabel:'The ring class field',mapReference:'Cox · Theorem 11.1(ii)',
          text:'Compare the completely split primes to identify the field generated by j with the ring class field.',
          citation:'Cox Theorem 11.1(ii), equations (11.29)–(11.33) and Proposition 8.20.',
          files:[['XYin/PhD/Cox/Theorem11_1/Main.lean','Theorem 11.1(ii) and the prime-set comparison']]},
      ],
      supplies:[],
    },
  ];

  // Both the route and the HTML landmarks use these map coordinates.
  const treasureLayouts={
    wide:{width:1000,height:520,stops:[[185,322],[495,142],[812,314]],
      trail:'M70 412C58 350 130 372 185 322S305 93 390 122 449 164 495 142S602 103 642 181 707 355 812 314'},
    narrow:{width:600,height:780,stops:[[178,150],[415,388],[185,625]],
      trail:'M70 80C93 32 151 49 178 150S197 318 300 297 479 315 415 388S465 504 349 540 165 512 185 625'},
  };

  function treasureLandmarkArt(index) {
    const drawings=[
      '<path d="M15 80L51 63 98 80 60 98Z" fill="#d6c49b"/><path d="M23 71L54 58 87 72 56 86Z" fill="#f8eac6"/><path d="M27 36V70L38 75V40M73 39V73L84 68V35" fill="#d5bd8e"/><path d="M24 34L54 16 88 33 56 48Z" fill="#c7ae7e"/><path d="M29 34L54 22 80 33 56 43Z" fill="#f3e2b8"/><path d="M44 46V76M58 49V79M69 44V74" stroke-width="6"/><path d="M43 77L54 83 69 77M20 82L56 97 96 80M35 56L39 54"/>',
      '<path d="M19 85L56 70 94 85 58 101Z" fill="#d6c49b"/><path d="M36 33L58 23 78 34V79L58 91 36 80Z" fill="#eddbaf"/><path d="M58 35V91L78 79V34Z" fill="#d1b989"/><path d="M29 33L55 4 84 31 59 45Z" fill="#af996f"/><path d="M55 4L59 45 29 33Z" fill="#d3bd8f"/><path d="M48 53V66L42 63V51ZM65 55V68L71 64V52Z" fill="#8f7954"/><path d="M51 87V73Q57 65 63 73V88" fill="#9c8256"/><path d="M56 4V-5L78 0 56 6" fill="#b06c48"/>',
      '<path d="M12 85Q53 66 101 83L61 101Z" fill="#d6c49b"/><path d="M30 55L60 43 89 54V79L60 94 30 80Z" fill="#be9864"/><path d="M30 55Q28 36 43 30L65 24Q83 27 89 54L60 68Z" fill="#ecd3a0"/><path d="M60 68V94L89 79V54Z" fill="#c4a16e"/><path d="M43 30Q57 31 60 68M65 24Q79 33 81 58M40 61V84M78 61V85"/><path d="M55 65L66 60V75L55 80Z" fill="#f6e6b7"/><circle cx="60" cy="70" r="2" fill="#8d7047"/><path d="M17 27L34 10M17 10L34 27" stroke="#a35b40" stroke-width="4"/>',
    ];
    return `<svg viewBox="0 -10 115 120" aria-hidden="true"><ellipse class="treasure-landmark-halo" cx="57" cy="78" rx="53" ry="29"/><g fill="none" stroke="#8d7550" stroke-width="1.6" stroke-linejoin="round" stroke-linecap="round">${drawings[index]}</g></svg>`;
  }

  function treasureTerrain(layout) {
    const {width:w,height:h,stops}=layout,narrow=w<700,rand=random('treasure-sea');
    const coast=(x,y,rx,ry,seed,scale=1)=>{
      const rows=outline(rx*scale,ry*scale,seed,15).map(([dx,dy])=>[x+dx,y+dy]);
      const middle=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2];
      return `M${middle(rows.at(-1),rows[0]).join(' ')}${rows.map((p,i)=>`Q${p.join(' ')} ${middle(p,rows[(i+1)%rows.length]).join(' ')}`).join('')}Z`;
    };
    const islands=stops.map(([x,y],i)=>{
      const rx=narrow?90:80,ry=narrow?49:40,seed=`reading-port-${i}`;
      return `<g class="treasure-chart-island"><path d="${coast(x,y,rx,ry,seed,1.48)}" fill="#e5d3a8" opacity=".65"/><path d="${coast(x,y,rx,ry,seed,1.28)}" fill="none" stroke="#f7eac7" stroke-width="2" opacity=".8"/><path d="${coast(x,y+4,rx,ry,seed)}" fill="#9f8354" opacity=".5"/><path d="${coast(x,y,rx,ry,seed)}" fill="#dfc997" stroke="#927448" stroke-width="1.5"/><path d="${coast(x,y-3,rx*.78,ry*.74,seed)}" fill="#c6ab76" opacity=".65"/><path d="M${x-rx*.56} ${y+ry*.15}q${rx*.4} ${ry*.65} ${rx*.87} ${ry*.1}" fill="none" stroke="#f9e9bc" stroke-width="2"/></g>`;
    }).join('');
    const waves=Array.from({length:30},()=>{
      const x=w*(.035+rand()*.93),y=h*(.05+rand()*.9);
      if(stops.some(([sx,sy])=>Math.abs(sx-x)<130&&Math.abs(sy-y)<100))return '';
      return `<path d="M${x-10} ${y}q7 5 14 0t14 0m-22 8q7 5 14 0t14 0"/>`;
    }).join('');
    const rose=[w*(narrow?.8:.88),h*.17],ship=[w*(narrow?.18:.48),h*(narrow?.54:.77)];
    const rhumbs=Array.from({length:8},(_,i)=>{const a=i*Math.PI/4;return `<path d="M${rose.join(' ')}l${Math.cos(a)*w*1.3} ${Math.sin(a)*h*1.5}"/>`;}).join('');
    return `<svg class="treasure-terrain" viewBox="0 0 ${w} ${h}" preserveAspectRatio="none" aria-hidden="true">
      <g fill="none" stroke="#9b8058" stroke-width=".8" opacity=".17">${rhumbs}<path d="M0 ${h*.5}H${w}M${w*.5} 0V${h}" stroke-dasharray="2 9"/></g>
      <g fill="none" stroke="#92774e" stroke-width="1.1" opacity=".4">${waves}</g>
      <path class="treasure-trail-underlay" d="${layout.trail}"/><path class="treasure-trail" d="${layout.trail}"/>
      ${islands}
      <g transform="translate(${rose.join(' ')})" stroke="#87673d" fill="none" opacity=".7"><circle r="28"/><circle r="33" stroke-width=".6"/><path d="M0-44L8-8 43 0 8 8 0 44-8 8-43 0-8-8Z"/><path d="M0-44V0L-8-8ZM43 0H0L8-8ZM0 44V0L8 8ZM-43 0H0L-8 8Z" fill="#87673d"/><text y="-50" text-anchor="middle" stroke="none" fill="#77582f" font-size="12" font-family="Georgia,serif">N</text></g>
      <g transform="translate(${ship.join(' ')})" stroke="#8e7047" stroke-width="1.5" stroke-linejoin="round"><path d="M-22 10H27L18 22H-9Z" fill="#c2a36d"/><path d="M0 10V-34M-10 23Q10 34 30 23" fill="none"/><path d="M-2-29L-22 5H-2ZM4-22L23 5H4Z" fill="#f6e9c9"/></g>
      <text class="treasure-sea-label" x="${w*.52}" y="${h*.95}" text-anchor="middle">SEA OF REFERENCES</text>
    </svg>`;
  }

  // Choose a free part of the visible chart without moving it or hiding the selected port.
  function placeTreasureNotes(bounds,landmarks,selected) {
    const pad=10,gap=12;
    const area={left:bounds.left+pad,top:bounds.top+pad,right:bounds.right-pad,bottom:bounds.bottom-pad};
    const aw=Math.max(1,area.right-area.left),ah=Math.max(1,area.bottom-area.top);
    const width=Math.min(330,aw),height=Math.min(350,ah,Math.max(130,ah*(aw<600?.46:.88)));
    const chosen=landmarks[selected],overlap=(a,b)=>Math.max(0,Math.min(a.right,b.right)-Math.max(a.left,b.left))*Math.max(0,Math.min(a.bottom,b.bottom)-Math.max(a.top,b.top));
    const candidates=[];
    const add=(left,top,w=width,h=height)=>candidates.push({left,top,width:w,height:h,right:left+w,bottom:top+h});
    add(area.right-width,area.top);add(area.left,area.top);add(area.right-width,area.bottom-height);add(area.left,area.bottom-height);
    if(chosen) {
      // A short panel above or below the port is preferable on a narrow chart.
      const above=Math.min(height,chosen.top-area.top-gap),below=Math.min(height,area.bottom-chosen.bottom-gap);
      if(above>=100)add(area.right-width,area.top,width,above);
      if(below>=100)add(area.right-width,area.bottom-below,width,below);
    }
    const score=box=>landmarks.reduce((total,rect,i)=>total+overlap(box,rect)*(i===selected?40:1),0)+(height-box.height)*width*.12;
    candidates.sort((a,b)=>score(a)-score(b));
    return candidates[0];
  }

  let paperGrainCache='';
  function paperGrain() {
    if(paperGrainCache)return paperGrainCache;
    // A small static tile, rather than a live noise filter over interactive text.
    const rand=random('old-sea-chart-paper');
    const specks=Array.from({length:210},()=>`<ellipse cx="${(rand()*240).toFixed(1)}" cy="${(rand()*240).toFixed(1)}" rx="${(.25+rand()*.7).toFixed(2)}" ry="${(.2+rand()*.4).toFixed(2)}" opacity="${(.06+rand()*.12).toFixed(2)}"/>`).join('');
    const fibres=Array.from({length:65},()=>{const x=rand()*240,y=rand()*240;return `<path d="M${x.toFixed(1)} ${y.toFixed(1)}q${(rand()*5+2).toFixed(1)} ${(rand()*3-1.5).toFixed(1)} ${(rand()*9+4).toFixed(1)} ${(rand()*3-1.5).toFixed(1)}"/>`;}).join('');
    const svg=`<svg xmlns="http://www.w3.org/2000/svg" width="240" height="240" viewBox="0 0 240 240"><g fill="#8b6838">${specks}</g><g fill="none" stroke="#8b6838" stroke-width=".45" opacity=".10">${fibres}</g></svg>`;
    paperGrainCache=`url("data:image/svg+xml,${encodeURIComponent(svg)}")`;
    return paperGrainCache;
  }

  function renderTreasureMap(container,plan,snapshot,onFile,navigation) {
    const scanned=new Set((snapshot.files||[]).map(file=>file.path));
    const fileLink=([path,label])=>`<li><span class="treasure-file-domain">${path.startsWith('XYin/ForMathlib/')?'ForMathlib · Shared library':'PhD · Research'}</span>${scanned.has(path)?`<button type="button" data-map-file="${esc(path)}" title="${esc(path)}">${esc(label)} <span aria-hidden="true">↗</span></button>`:`<span>${esc(label)} · Not in the current scan</span>`}<small>${esc(path)}</small></li>`;
    const bibliography=plan.bibliography?`<div class="treasure-book"><span class="treasure-eyebrow">The source book</span><p>${esc(plan.bibliography.authors)} · <cite>${esc(plan.bibliography.work)}</cite></p><a href="${esc(plan.bibliography.url)}" target="_blank" rel="noopener noreferrer">Author’s book &amp; errata ↗</a><small>${esc(plan.bibliography.note)}</small></div>`:'';
    let selected=null;
    container.classList.remove('map-has-selection');
    container.innerHTML=`<section class="island-map treasure-map${viewState.expanded?' is-expanded':''}" aria-label="${esc(plan.label)} treasure map">
      ${historyControls('treasure')}
      <button class="map-expand treasure-expand" type="button" data-treasure-action="expand" aria-pressed="${viewState.expanded}">${viewState.expanded?'Exit expanded map':'Expand map'}</button>
      <div class="treasure-clouds" aria-hidden="true">${fogField()}</div>
      <div class="treasure-sheet" style="--paper-grain:${esc(paperGrain())}">
      <div class="treasure-paper-skin" aria-hidden="true"><div class="treasure-paper-shadow"></div></div>
      <div class="treasure-paper">
        <header class="treasure-heading"><div class="treasure-title">
          <span class="treasure-eyebrow">Planned voyage · A mathematical sea chart</span>
          <h2 tabindex="-1">${esc(plan.label)}</h2><p>${esc(plan.subtitle)}</p>
        </div><div class="treasure-goal"><span class="treasure-eyebrow">The treasure</span><div class="treasure-formula">${esc(plan.formula)}</div><p>${esc(plan.destination)}</p></div></header>
        <div class="treasure-route-heading"><h3>Suggested reading voyage</h3><span>Choose a port to open its field notes</span></div>
        <div class="treasure-landscape"><div class="treasure-cartography">
          <div class="treasure-terrain-wide">${treasureTerrain(treasureLayouts.wide)}</div><div class="treasure-terrain-narrow">${treasureTerrain(treasureLayouts.narrow)}</div>
          <ol class="treasure-landmarks" aria-label="Reading ports">${plan.waypoints.map((point,i)=>{
            const wide=treasureLayouts.wide,narrow=treasureLayouts.narrow;
            const position=(layout,axis)=>100*layout.stops[i][axis]/(axis?layout.height:layout.width);
            return `<li style="--landmark-x:${position(wide,0)}%;--landmark-y:${position(wide,1)}%;--landmark-narrow-x:${position(narrow,0)}%;--landmark-narrow-y:${position(narrow,1)}%"><button type="button" class="treasure-landmark" data-treasure-landmark="${i}" aria-label="${i+1}. ${esc(point.title)} — ${esc(point.mapReference)}" aria-expanded="false" aria-controls="treasure-field-notes"><span class="treasure-landmark-number" aria-hidden="true">${i+1}</span>${treasureLandmarkArt(i)}<span class="treasure-landmark-name">${esc(point.mapLabel)}</span><span class="treasure-landmark-reference">${esc(point.mapReference)}</span><span class="treasure-landmark-hint" aria-hidden="true">Open field notes ↗</span></button></li>`;
          }).join('')}</ol>
        <section class="treasure-field-notes" id="treasure-field-notes" aria-labelledby="treasure-notes-title" hidden></section>
        </div></div>
        <details class="treasure-chart-notes"><summary>About this chart</summary><p class="treasure-goal-detail"><strong>The treasure.</strong> ${esc(plan.destination)}</p><p>${esc(plan.note)}</p><p>The dotted sea route suggests a reading order; it does not represent scanned imports or completed work.</p></details>
      </div></div>
    </section>`;
    const map=container.querySelector('.treasure-map'),panel=container.querySelector('.treasure-field-notes'),chart=container.querySelector('.treasure-cartography'),paper=container.querySelector('.treasure-paper');
    const landmarks=[...container.querySelectorAll('[data-treasure-landmark]')];
    const fog=mountFog(container.querySelector('.treasure-clouds .map-fog-field'),{frameWidth:FOG_WIDTH,frameHeight:FOG_HEIGHT,chartHeight:FOG_HEIGHT,cameraY:FOG_HEIGHT/2},{x:0,y:0,zoom:1});
    let placementFrame=0;
    function positionNotes() {
      if(selected===null)return;
      const rect=chart.getBoundingClientRect(),paperRect=paper.getBoundingClientRect();
      const paperClips=['auto','scroll'].includes(root.getComputedStyle(paper).overflowY);
      const top=Math.max(rect.top,0,paperClips?paperRect.top:0),bottom=Math.min(rect.bottom,root.innerHeight,paperClips?paperRect.bottom:root.innerHeight);
      const left=Math.max(rect.left,0),right=Math.min(rect.right,root.innerWidth);
      // The chart can be scrolled out of view without closing or jumping to its notes.
      if(bottom-top<60||right-left<60){panel.style.visibility='hidden';return;}
      panel.style.visibility='';
      const bounds={left:left-rect.left,top:top-rect.top,right:right-rect.left,bottom:bottom-rect.top};
      const ports=landmarks.map(button=>{const r=button.getBoundingClientRect();return {left:r.left-rect.left,top:r.top-rect.top,right:r.right-rect.left,bottom:r.bottom-rect.top};});
      const position=placeTreasureNotes(bounds,ports,selected);
      Object.assign(panel.style,{left:`${position.left}px`,top:`${position.top}px`,width:`${position.width}px`,height:`${position.height}px`});
    }
    function queuePlacement(){if(selected!==null&&!placementFrame)placementFrame=root.requestAnimationFrame(()=>{placementFrame=0;positionNotes();});}
    function setExpanded(expanded) {
      viewState.expanded=expanded;map.classList.toggle('is-expanded',expanded);
      const button=container.querySelector('[data-treasure-action="expand"]');
      button.textContent=expanded?'Exit expanded map':'Expand map';button.setAttribute('aria-pressed',String(expanded));
      positionNotes();
    }
    function closeNotes() {
      const previous=selected;selected=null;panel.hidden=true;panel.innerHTML='';
      landmarks.forEach(button=>button.setAttribute('aria-expanded','false'));
      landmarks[previous]?.focus({preventScroll:true});
    }
    function openNotes(index) {
      if(!Number.isInteger(index)||!plan.waypoints[index])return;
      if(selected===index){closeNotes();return;}
      selected=index;const point=plan.waypoints[index];
      landmarks.forEach((button,i)=>button.setAttribute('aria-expanded',String(i===index)));
      panel.hidden=false;
      panel.innerHTML=`<div class="treasure-notes-top"><span class="treasure-eyebrow">Field notes · Port ${index+1} of ${plan.waypoints.length}</span><button type="button" data-treasure-action="close-notes" aria-label="Close field notes">×</button></div><div class="treasure-notes-body"><h3 id="treasure-notes-title" tabindex="-1">${esc(point.title)}</h3><p class="treasure-reading-note">${esc(point.text)}</p><div class="treasure-reference">${point.authors?`<span>${esc(point.authors)}</span><cite>${esc(point.work)}</cite>`:''}<p>${esc(point.citation)}</p>${point.url?`<a href="${esc(point.url)}" target="_blank" rel="noopener noreferrer">${esc(point.link)} ↗</a>`:''}${bibliography}</div>${point.files.length?`<section class="treasure-local"><h4>Existing repository material</h4><ul>${point.files.map(fileLink).join('')}</ul></section>`:''}${index===0&&plan.supplies.length?`<section class="treasure-local"><h4>Provisions from the repository</h4><ul>${plan.supplies.map(fileLink).join('')}</ul></section>`:''}</div>`;
      positionNotes();
      panel.querySelector('h3').focus({preventScroll:true});
    }
    const click=event=>{
      const target=event.target.closest('[data-treasure-action],[data-map-file],[data-treasure-landmark]');if(!target)return;
      if(target.dataset.treasureLandmark!==undefined)openNotes(Number(target.dataset.treasureLandmark));
      else if(target.dataset.mapFile)onFile?.(target.dataset.mapFile);
      else if(target.dataset.treasureAction==='back')navigation.back();
      else if(target.dataset.treasureAction==='home')navigation.home();
      else if(target.dataset.treasureAction==='expand')setExpanded(!viewState.expanded);
      else if(target.dataset.treasureAction==='close-notes')closeNotes();
    };
    const keydown=event=>{
      if(event.key!=='Escape')return;
      if(selected!==null){event.preventDefault();closeNotes();}
      else if(viewState.expanded)setExpanded(false);
    };
    container.addEventListener('click',click);container.addEventListener('keydown',keydown);
    root.addEventListener('scroll',queuePlacement,{passive:true});paper.addEventListener('scroll',queuePlacement,{passive:true});
    root.addEventListener('resize',queuePlacement,{passive:true});
    const resizeObserver=new root.ResizeObserver(queuePlacement);resizeObserver.observe(chart);
    container.querySelector('.treasure-heading h2').focus({preventScroll:true});
    return ()=>{fog.dispose();container.removeEventListener('click',click);container.removeEventListener('keydown',keydown);root.removeEventListener('scroll',queuePlacement);paper.removeEventListener('scroll',queuePlacement);root.removeEventListener('resize',queuePlacement);resizeObserver.disconnect();if(placementFrame)root.cancelAnimationFrame(placementFrame);};
  }

  function plannedIslands() {
    // Visual plans only: these landmarks do not enter the scanned dependency graph.
    return `<g class="map-planned-islands">
      <defs>
        <linearGradient id="map-planned-fade" x1="0" y1="-40" x2="0" y2="65" gradientUnits="userSpaceOnUse"><stop offset="0" stop-color="white"/><stop offset=".55" stop-color="white" stop-opacity=".78"/><stop offset="1" stop-color="white" stop-opacity=".08"/></linearGradient>
        <mask id="map-planned-mist" x="-110" y="-70" width="220" height="150" maskUnits="userSpaceOnUse"><rect x="-110" y="-70" width="220" height="150" fill="url(#map-planned-fade)"/></mask>
        <filter id="map-planned-wisp" x="-20%" y="-60%" width="140%" height="220%"><feGaussianBlur stdDeviation="5"/></filter>
      </defs>
      ${plannedCharts.map(plan=>{
        const vertices=outline(70,34,plan.id,9);
        return `<g class="map-planned-island" data-map-plan="${esc(plan.id)}" transform="translate(${plan.x} ${plan.y})" role="button" tabindex="0" aria-label="${esc(plan.label)} — Open the treasure map and mathematical references">
          <title>${esc(plan.label)} · Open the treasure map</title>
          <rect class="map-planned-hit" x="-108" y="-55" width="216" height="${135+plan.lines.length*24}" rx="20" fill="transparent"/>
          <g aria-hidden="true" opacity=".58" mask="url(#map-planned-mist)">
            <polygon points="${points(vertices.map(([x,y])=>[x*1.13,y*1.13]),16)}" fill="#d8e3db"/>
            <polygon points="${points(vertices,14)}" fill="#a5b8b2"/>
            <polygon points="${points(vertices)}" fill="#bdcbb1" stroke="#e8ecdb" stroke-width="2"/>
            <polygon points="${points([vertices[5],vertices[6],vertices[7],[16,9],[-22,12]])}" fill="#e0e5cc"/>
            ${tree(-24,-1,13,'#90a696')}${tree(17,-8,16,'#95aa99')}${tree(37,8,10,'#90a696')}
          </g>
          <path aria-hidden="true" d="M-94 13Q-58-2-25 15T38 16Q71 7 99 22L103 53H-99Z" fill="#fff" opacity=".58" filter="url(#map-planned-wisp)"/>
          <g aria-hidden="true" text-anchor="middle">${plan.lines.map((line,i)=>`<text class="map-planned-name" y="${62+i*24}">${esc(line)}</text>`).join('')}<text class="map-planned-status" y="${62+plan.lines.length*24}">Planned · Open chart ↗</text></g>
        </g>`;
      }).join('')}
    </g>`;
  }

  const shorten=(text,length=27)=>String(text).length>length?String(text).slice(0,length-1)+'…':String(text);
  function localDimensions(count) {
    const columns=Math.min(3,Math.max(1,count)),rows=Math.max(1,Math.ceil(count/columns));
    return {columns,rows,height:[0,600,800,980,1120][rows]||1120};
  }
  function localPositions(content,boundaries,dimensions) {
    const result=new Map(),{columns,rows,height}=dimensions;
    const firstY=rows===1?365:320,step=rows>1?(height-185-firstY)/(rows-1):0;
    content.forEach((node,i)=>result.set(node.id,{x:CX+(i%columns-(columns-1)/2)*390,y:firstY+Math.floor(i/columns)*step,r:145,ry:62,height:12}));
    boundaries.forEach((node,i)=>result.set(node.id,{x:CX+(i-(boundaries.length-1)/2)*255,y:125,r:111,ry:34,height:0}));
    return result;
  }
  function localTerrain(kind,height) {
    const bottom=height-45;
    return `<g class="map-local-terrain" aria-hidden="true"><path d="M134 260L1262 239 1331 315 1322 ${bottom-67} 1225 ${bottom} 188 ${bottom-3} 107 ${bottom-83} 110 329Z" fill="#608d80" opacity=".23" transform="translate(0 19)"/><path d="M134 260L1262 239 1331 315 1322 ${bottom-67} 1225 ${bottom} 188 ${bottom-3} 107 ${bottom-83} 110 329Z" fill="${kind==='library'?'#d0ddbe':'#e2d5b2'}" stroke="#f4eed4" stroke-width="8"/><path d="M170 286L1240 272 1289 326 1286 ${bottom-84} 1209 ${bottom-37} 204 ${bottom-35} 148 ${bottom-97} 150 340Z" fill="none" stroke="#f4eed4" stroke-width="2" opacity=".7"/></g>`;
  }
  function labelLines(text,length=23) {
    const words=String(text).split(/\s+/),lines=[''];
    for(const word of words){const last=lines.length-1;if(!lines[last]||lines[last].length+word.length+1<=length)lines[last]+=(lines[last]?' ':'')+word;else lines.push(word);}
    if(lines.length>2)return [shorten(lines[0],length),shorten(lines.slice(1).join(' '),length)];
    return lines.map(line=>shorten(line,length));
  }
  function localNode(node,p) {
    const isFile=node.type==='file',boundary=node.boundary,approach=node.type==='approach';
    const subtitle=boundary?(node.kind==='library'?'FORMATHLIB · OUTSIDE':node.kind==='mathlib'?'MATHLIB':node.kind==='external'?'EXTERNAL DEPENDENCY':'OUTSIDE THIS PROJECT'):approach?'APPROACH':isFile?'FILE':'SUBPROJECT';
    const names=boundary||isFile?[shorten(node.label,24)]:labelLines(node.label),parentPath=isFile?node.filePath.split('/').slice(0,-1).join('/'):'';
    const pathHint=parentPath.length>35?'…'+parentPath.slice(-34):parentPath;
    const icon=boundary?`<path d="M-16-8H15M7-16l9 8-9 8" fill="none" stroke="#527f75" stroke-width="4"/>`:isFile?'<path d="M-25-58H11L29-40V12H-25Z" fill="#fffced" stroke="#99b09a" stroke-width="2"/><path d="M11-58V-40H29" fill="#d5dfc4"/><path d="M-14-28H17m-31 13h31m-31 13h23" stroke="#a3b69c" stroke-width="3"/>':`${house(-20,-4,approach?'#aa855f':'#5f8b74',1.2)}${house(22,7,approach?'#aa855f':'#5f8b74',.9)}`;
    return `<g class="map-island map-local-node${boundary?' map-boundary-node':''}${isFile?' map-file-node':''}${approach?' map-approach-node':''}${warningClasses(node)}" data-map-island="${esc(node.id)}" transform="translate(${p.x} ${p.y})" role="button" tabindex="0" aria-label="${esc(node.label)} — ${esc(subtitle)}${isFile?' · '+esc(node.filePath):approach?' · Goal: '+esc(node.targetLabel):''}${warningSummary(node)?' · '+esc(warningSummary(node)):''}" aria-pressed="false"><title>${esc(node.filePath||node.label)}${approach?' · '+esc(node.targetLabel):''}${warningSummary(node)?' · '+esc(warningSummary(node)):''}</title><rect class="map-local-ground" x="${-p.r}" y="${boundary?-36:-79}" width="${p.r*2}" height="${boundary?92:151}" rx="${boundary?15:28}" fill="${boundary?'#e8f2e4':isFile?'#f3edd9':approach?'#ead6b0':'#bdd2af'}" stroke="${boundary?'#c9dfd0':'#f8f0d9'}" stroke-width="3"/>${icon}${names.map((name,i)=>`<text class="map-local-name" text-anchor="middle" y="${boundary?29:38+i*27}">${esc(name)}</text>`).join('')}${isFile?`<text class="map-local-path" text-anchor="middle" y="63">${esc(pathHint)}</text>`:''}<text class="map-local-domain" text-anchor="middle" y="${boundary?76:100}">${esc(subtitle)}${!boundary&&!isFile?' · '+plural(node.files.length,'file'):''}</text>${approach?`<text class="map-local-target" text-anchor="middle" y="123">${esc(shorten(node.targetLabel,40))}</text>`:''}${warningMarkers(node,p.r-12,boundary?-36:-77)}<rect class="map-selection-shore" x="${-p.r-6}" y="${boundary?-42:-85}" width="${p.r*2+12}" height="${boundary?104:163}" rx="${boundary?19:32}" fill="none" stroke="white" stroke-width="3"/></g>`;
  }

  function mount(container,options) {
    let dispose=()=>{};
    const render=()=>{dispose();dispose=renderMap(container,options,{
      navigate(scope){
        if(['projectId','kind','approachId','plannedId'].some(key=>viewState.scope?.[key]!==scope?.[key]))viewState.history.push(viewState.scope);
        viewState.scope=scope;reset();render();
      },
      back(){const plannedId=viewState.scope?.plannedId;viewState.scope=viewState.history.length?viewState.history.pop():null;reset();render();restorePlanFocus(plannedId);},
      home(){const plannedId=viewState.scope?.plannedId;viewState.scope=null;viewState.history=[];reset();render();restorePlanFocus(plannedId);},
      refresh(){render();},
    });};
    function restorePlanFocus(id){if(id)container.querySelector(`[data-map-plan="${id}"]`)?.focus({preventScroll:true});}
    function reset(){viewState.page=0;viewState.query='';viewState.selected=null;viewState.unresolved=false;viewState.zoom=1;viewState.x=0;viewState.y=0;}
    render();
    return ()=>dispose();
  }

  function renderMap(container, {config, snapshot, onProject, onFile}, navigation) {
    const plan=plannedCharts.find(chart=>chart.id===viewState.scope?.plannedId);
    if(plan)return renderTreasureMap(container,plan,snapshot,onFile,navigation);
    const worldGraph=root.XYinMapModel.build(config,snapshot);
    let local=viewState.scope?root.XYinMapModel.projectView(config,snapshot,viewState.scope,worldGraph):null;
    if(local&&!local.valid){local=null;Object.assign(viewState,{scope:null,history:[],page:0,query:'',selected:null,unresolved:false,zoom:1,x:0,y:0});}
    if(local){viewState.scope=local.scope;if(local.scopeAdjusted)Object.assign(viewState,{page:0,query:'',selected:null,unresolved:false,zoom:1,x:0,y:0});}
    const graph=local||worldGraph,nodes=new Map(graph.nodes.map(node=>[node.id,node]));
    const unresolved=graph.unresolvedImports||[],allEdges=graph.edges;
    const content=graph.nodes.filter(node=>!node.boundary),term=viewState.query.toLocaleLowerCase();
    const matching=local?content.filter(node=>[node.label,node.filePath,node.targetLabel].some(value=>String(value||'').toLocaleLowerCase().includes(term))):content;
    const pages=Math.max(1,Math.ceil(matching.length/12));viewState.page=Math.max(0,Math.min(viewState.page,pages-1));
    const visible=local?matching.slice(viewState.page*12,viewState.page*12+12):content;
    const visibleIds=new Set(visible.map(node=>node.id));
    const boundaryNodes=local?graph.nodes.filter(node=>node.boundary):[];
    const connectedBoundary=boundaryNodes.filter(node=>allEdges.some(edge=>(edge.from===node.id&&visibleIds.has(edge.to))||(edge.to===node.id&&visibleIds.has(edge.from))));
    const visibleBoundary=connectedBoundary.slice(0,5);
    const drawnNodes=local?[...visible,...visibleBoundary]:graph.nodes;
    const dimensions=localDimensions(visible.length),chartHeight=local?dimensions.height:H,cameraY=local?chartHeight/2:CY;
    const marginX=local?0:100,marginY=local?0:85,frameWidth=W+marginX*2,frameHeight=chartHeight+marginY*2;
    const coast=coastalProfile(local,chartHeight);
    const coords=local?localPositions(visible,visibleBoundary,dimensions):positions(graph.nodes);
    const edges=allEdges.filter(edge=>edge.from!==edge.to&&coords.has(edge.from)&&coords.has(edge.to));
    const project=local?config.projects.find(row=>row.id===local.scope.projectId):null;
    const scopeInfo=local?{id:'__scope__',kind:local.scope.kind,type:'scope',label:local.title,description:local.description,
      projectId:project.id,files:local.files,categoryLabel:config.categories.find(row=>row.id===project.categoryId)?.label||'',
      warnings:local.warnings||[],approachWarnings:local.approachWarnings||[],notes:[],moduleNames:[]}:null;
    let hover=null,dragging=null,dragged=false;
    if(!nodes.has(viewState.selected)&&!(local&&viewState.selected==='__scope__'))viewState.selected=null;
    const categoryName = node => node.kind === 'mathlib' ? 'Mathlib' : node.kind === 'library' ? 'ForMathlib' : node.kind === 'external' ? 'External dependencies' : node.categoryLabel || 'Research';
    const options=graph.nodes.map(node=>`<option value="${esc(node.id)}">${esc(node.label)}${['mathlib','external'].includes(node.kind)?'':` · ${esc(categoryName(node))}`}</option>`).join('');
    const seaMarks=Array.from({length:44},(_,i)=>{const rand=random(`sea-${i}`),x=100+rand()*(W-200),y=100+rand()*(H-200);return `<path d="M${x.toFixed(1)} ${y.toFixed(1)}q8 4 17 0t17 0"/>`;}).join('');
    const layerKey='<div class="map-chart-key"><span><i class="map-key-mathlib" aria-hidden="true"></i>Mathlib · Main island</span><span><i class="map-key-library" aria-hidden="true"></i>ForMathlib · Harbours</span><span><i class="map-key-research" aria-hidden="true"></i>Research · Outer islands</span></div>';
    container.innerHTML=`<section class="island-map${local?' is-local-map':''}${viewState.expanded?' is-expanded':''}" aria-label="Repository archipelago">
      ${historyControls('map',!local)}
      ${local?`<div class="map-local-header"><nav class="map-breadcrumbs" aria-label="Map location"><div class="map-breadcrumb-parents">${local.breadcrumbs.slice(0,-1).map((crumb,i)=>`<button type="button" data-map-breadcrumb="${i}">${esc(crumb.label)}</button><span aria-hidden="true">/</span>`).join('')}</div><h2 aria-current="page" title="${esc(local.title)}">${esc(local.title)}</h2></nav><div class="map-local-actions"><span class="map-detail-eyebrow">${local.scope.kind==='library'?'ForMathlib harbour':'Research island'}${local.scope.approachId?' · Approach':''}</span>${scopeAlertButtons(scopeInfo)}<button type="button" class="map-expand" data-map-action="project-details">Project details</button></div></div>`:''}
      <div class="map-chart-toolbar">${local?`<div class="map-chart-key"><span>${plural(local.files.length,'file')} in this ${local.scope.approachId?'approach':'project'}</span><span>${plural(content.filter(node=>node.type==='project').length,'subproject')}</span>${content.some(node=>node.type==='approach')?`<span>${plural(content.filter(node=>node.type==='approach').length,'approach')}</span>`:''}</div>`:''}<div class="map-toolbar-actions"><button type="button" class="map-unresolved-button${unresolved.length?' has-unresolved':''}" data-map-action="unresolved" aria-label="Unresolved imports: ${unresolved.length}" aria-pressed="${viewState.unresolved}">Unresolved imports <span>${unresolved.length}</span></button>${local?`<label class="map-entry-search"><span class="sr-only">Search this map</span><input type="search" data-map-search aria-label="Search this map" placeholder="Find a subproject or file…" value="${esc(viewState.query)}"></label>`:`<label class="map-island-finder"><span class="sr-only">Go to an island</span><select data-map-select aria-label="Go to an island"><option value="">Find an island…</option>${options}</select></label>`}<button class="map-expand" type="button" data-map-action="expand" aria-pressed="${viewState.expanded}">${viewState.expanded?'Exit expanded map':'Expand map'}</button></div></div>
      <div class="map-board">
        ${fogField()}
        <svg class="map-chart" viewBox="${-marginX} ${-marginY} ${frameWidth} ${frameHeight}" preserveAspectRatio="xMidYMid meet" aria-label="Interactive map of Mathlib, ForMathlib and research projects" role="group">
          <defs><radialGradient id="map-coastal-water"><stop offset="0" stop-color="#88c9c0"/><stop offset=".57" stop-color="#86c8c5"/><stop offset=".86" stop-color="#a6dcd4"/><stop offset="1" stop-color="#c2e7de"/></radialGradient><filter id="map-coastal-softness" x="-15%" y="-20%" width="130%" height="140%"><feGaussianBlur stdDeviation="18"/></filter><filter id="map-soft-shadow" x="-30%" y="-60%" width="160%" height="220%"><feGaussianBlur stdDeviation="8"/></filter><marker id="map-route-arrow" viewBox="0 0 8 8" refX="6" refY="4" markerWidth="6" markerHeight="6" orient="auto"><path d="M1 1L6 4 1 7" fill="none" stroke="#fffef1" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"/></marker></defs>
          <g class="map-world">
            ${local?'':plannedIslands()}
            ${coastalWater(coast)}
            <g class="map-sea-marks" fill="none" stroke="#e7fbef" stroke-width="1.4" opacity=".22">${seaMarks}</g>
            ${local?localTerrain(local.scope.kind,chartHeight):harbourFoundations(graph.nodes,coords)}
            ${local?`<g class="map-region-labels" text-anchor="middle"><text class="map-local-boundary-label" x="${CX}" y="49">${visibleBoundary.length?'CONNECTIONS BEYOND THIS MAP':'PROJECT MAP'}</text>${!visible.length?`<text class="map-local-empty" x="${CX}" y="${chartHeight/2+45}">${term?'No matching subprojects or files':'No subprojects or scanned files yet'}</text>`:''}</g>`:`<g class="map-region-labels" text-anchor="middle"><text class="map-harbour-title" x="${CX}" y="260">ForMathlib</text><text class="map-harbour-subtitle" x="${CX}" y="286">HARBOURS ON MATHLIB</text><text class="map-outer-title" x="1140" y="165">RESEARCH WATERS</text></g>`}
            <g class="map-routes" aria-hidden="true">${edges.map(edge=>{const d=routePath(coords.get(edge.from),coords.get(edge.to));return `<g class="map-route-group${edge.imports.some(i=>i.warning)?' map-route-warning':''}" data-map-route="${esc(edge.id)}" hidden><path class="map-route-shadow" d="${d}"/><path class="map-route" d="${d}" marker-end="url(#map-route-arrow)"/></g>`;}).join('')}</g>
            <g class="map-islands">${[...drawnNodes].sort((a,b)=>coords.get(a.id).y-coords.get(b.id).y).map(node=>local?localNode(node,coords.get(node.id)):node.kind==='external'?beacon(node,coords.get(node.id)):node.kind==='library'?harbour(node,coords.get(node.id)):island(node,coords.get(node.id))).join('')}</g>
          </g>
        </svg>
        <div class="map-compass" aria-hidden="true"><span>N</span><svg viewBox="0 0 36 40"><path d="M18 3L24 27 18 22 12 27Z" fill="#598c88"/><path d="M18 3V22L12 27Z" fill="#edf6e8"/></svg></div>
        <div class="map-zoom-controls" aria-label="Map navigation"><button type="button" data-map-action="zoom-in" aria-label="Zoom in" title="Zoom in">+</button><button type="button" data-map-action="zoom-out" aria-label="Zoom out" title="Zoom out">−</button><button type="button" data-map-action="reset" aria-label="Reset map view" title="Reset map view">↺</button></div>
        <div class="map-chart-caption"><span class="map-caption-dot"></span><span data-map-caption>Hover over an island to trace its imports. Click to explore.</span></div>
        <aside class="map-details" aria-label="Selected island" hidden></aside>
      </div>
      <div class="map-status-bar">${local?'':layerKey}<div class="map-warning-legend" aria-label="Warning symbols"><span>${warningIcon('approaches')}Multiple approaches</span><span>${warningIcon('imports')}ForMathlib import warning</span></div>${local?`<div class="map-page-controls"><span>${matching.length?`${viewState.page*12+1}–${Math.min((viewState.page+1)*12,matching.length)} of ${matching.length} entries`:'No matching entries'}${term?' · filtered':''}</span><div><button type="button" data-map-action="previous-page" aria-label="Previous map page" ${viewState.page===0?'disabled':''}>←</button><span>Page ${viewState.page+1} of ${pages}</span><button type="button" data-map-action="next-page" aria-label="Next map page" ${viewState.page===pages-1?'disabled':''}>→</button></div></div>`:''}</div>
      <div class="map-footnote"><span><i class="map-route-sample"></i>White routes follow direct imports: importing project → dependency.</span><span>${local?'Visible entries only · Open Project details for all imports':'Drag to explore · Use + / − to zoom · Click an island or harbour to enter'}</span></div>
    </section>`;
    const map=container.querySelector('.island-map'), chart=container.querySelector('.map-chart'), world=container.querySelector('.map-world'), panel=container.querySelector('.map-details'), select=container.querySelector('[data-map-select]'), caption=container.querySelector('[data-map-caption]');
    const islandElements=[...container.querySelectorAll('[data-map-island]')], routeElements=new Map([...container.querySelectorAll('[data-map-route]')].map(el=>[el.dataset.mapRoute,el]));
    let cameraFrame=0;
    const fog=mountFog(container.querySelector('.map-fog-field'),{frameWidth,frameHeight,chartHeight,cameraY},viewState);
    function updateCamera() {
      container.querySelector('[data-map-action="zoom-out"]').disabled=viewState.zoom<=.75;
      container.querySelector('[data-map-action="zoom-in"]').disabled=viewState.zoom>=2.8;
      if(!cameraFrame)cameraFrame=root.requestAnimationFrame(()=>{
        cameraFrame=0;
        world.setAttribute('transform',`translate(${CX+viewState.x} ${cameraY+viewState.y}) scale(${viewState.zoom}) translate(${-CX} ${-cameraY})`);
        fog.updateCamera(viewState);
      });
    }
    function updateHighlight() {
      const candidate=hover||viewState.selected,id=nodes.has(candidate)?candidate:null, connected=new Set(id?[id]:[]);
      edges.forEach(edge=>{const active=!!id&&(edge.from===id||edge.to===id);routeElements.get(edge.id).toggleAttribute('hidden',!active);if(active){connected.add(edge.from);connected.add(edge.to);}});
      islandElements.forEach(el=>{const own=el.dataset.mapIsland;el.classList.toggle('is-highlighted',own===id);el.classList.toggle('is-connected',!!id&&connected.has(own));el.classList.toggle('is-dimmed',!!id&&!connected.has(own));el.setAttribute('aria-pressed',String(own===viewState.selected));});
      if(id){const node=nodes.get(id),out=allEdges.filter(e=>e.from===id&&e.to!==id),incoming=allEdges.filter(e=>e.to===id&&e.from!==id),missing=unresolved.filter(entry=>entry.from===id);caption.textContent=`${node.label} · ${plural(out.length,'outgoing route')} · ${plural(incoming.length,'incoming route')}${missing.length?` · ${plural(missing.length,'unresolved import')}`:''}${warningSummary(node)?' · '+warningSummary(node):''}`;}
      else caption.textContent=viewState.unresolved?(unresolved.length?'Unresolved imports have no confirmed destination on this map.':'No unresolved imports in the current scan.'):local?'Hover to trace imports. Click a subproject to enter or a file to inspect.':'Hover to trace imports. Click an island or harbour to enter.';
    }
    function fileButton(path, text) {return `<button type="button" class="map-file-link" data-map-file="${esc(path)}" title="${esc(path)}">${esc(text||filename(path))}</button>`;}
    const evidenceLabel=kind=>kind==='installed-source'?'Installed source':kind==='historical-build'?'Historical build record':'Recorded dependency evidence';
    const environmentLabel=id=>id==='aintlib-bridge'?'AINTLIB bridge environment':(config.environments||[]).find(item=>item.id===id)?.label||id;
    function evidenceRow(entry) {
      const target=entry.targetPath?`<span class="map-import-target">Dependency: ${fileButton(entry.targetPath)}</span>`:`<span class="map-import-target">${entry.package?`${esc(entry.package)} · ${evidenceLabel(entry.evidenceKind)}`:'Mathlib module'}</span>`;
      const context=entry.resolution==='local-alias'?'Local source · AINTLIB bridge environment':entry.environment?environmentLabel(entry.environment):'';
      return `<li>${fileButton(entry.path)}${entry.line?`<span class="map-import-target">Line ${esc(entry.line)}</span>`:''}<code>import ${esc(entry.module)}</code>${target}${context?`<span class="map-resolution-note">${esc(context)}</span>`:''}${entry.evidenceKind==='historical-build'?'<span class="map-resolution-note">Recorded separately; not a current build check.</span>':''}${entry.warning?'<span class="map-warning-text">ForMathlib import warning</span>':''}</li>`;
    }
    function unresolvedRow(entry) {
      return `<li>${fileButton(entry.path)}${entry.line?`<span class="map-import-target">Line ${esc(entry.line)}</span>`:''}<code>import ${esc(entry.module)}</code><p>${esc(entry.reason||'No matching local module or external dependency evidence was found.')}</p>${entry.warning?'<span class="map-warning-text">ForMathlib import warning</span>':''}</li>`;
    }
    function unresolvedPanel() {
      const groups=new Map();
      unresolved.forEach(entry=>{if(!groups.has(entry.from))groups.set(entry.from,[]);groups.get(entry.from).push(entry);});
      return `<div class="map-details-top"><span class="map-detail-eyebrow">Import resolution</span><button type="button" data-map-action="clear" class="map-close" aria-label="Close map details">×</button></div><h2>Unresolved imports</h2><p class="map-detail-note">These imports have no confirmed local source or external dependency evidence. They are listed separately and do not create a destination or route on the map.</p>${unresolved.length?[...groups].map(([id,entries])=>`<section class="map-detail-section"><h3>${esc(nodes.get(id)?.label||'Uncategorised')} <small>${entries.length}</small></h3>${nodes.has(id)?`<button type="button" class="map-text-button" data-map-node="${esc(id)}">Explore project ↗</button>`:''}<ul class="map-unresolved-list">${entries.map(unresolvedRow).join('')}</ul></section>`).join(''):'<p class="map-resolution-clear">No unresolved imports in the current scan.</p>'}<p class="map-detail-scope">Resolution identifies the destination of an import. It does not certify a successful build. Refresh scan after changing sources or dependencies.</p>`;
    }
    function externalEvidence(rows) {
      const sources=new Map();
      rows.flatMap(row=>row.imports).filter(entry=>entry.package).forEach(entry=>{
        const key=JSON.stringify([entry.package,entry.environment,entry.evidenceKind]);
        if(!sources.has(key))sources.set(key,entry);
      });
      return sources.size?`<section class="map-detail-section"><h3>Dependency sources</h3><ul class="map-dependency-sources">${[...sources.values()].map(entry=>`<li><strong>${esc(entry.package)}</strong><span>${evidenceLabel(entry.evidenceKind)}</span>${entry.environment?`<small>${esc(environmentLabel(entry.environment))}</small>`:''}</li>`).join('')}</ul><p class="map-detail-empty">Installed sources and historical build records are different evidence. Neither is a current build check.</p></section>`:'';
    }
    function routeDetails(rows,incoming) {
      return rows.map(edge=>{const other=nodes.get(incoming?edge.from:edge.to);return `<details class="map-route-detail"><summary><span class="map-route-direction">${incoming?'←':'→'}</span><span>${esc(other.label)}<small>${esc(categoryName(other))}</small></span><span class="map-evidence-count">${edge.imports.length}</span></summary><div class="map-route-evidence"><button class="map-text-button" type="button" data-map-node="${esc(other.id)}">Explore ${esc(other.label)} ↗</button><p>${incoming?'Imports in the other island that use this one.':'Imports in this island that use the dependency.'}</p><ul>${edge.imports.map(evidenceRow).join('')}</ul></div></details>`;}).join('');
    }
    function updatePanel() {
      const node=viewState.selected==='__scope__'?scopeInfo:nodes.get(viewState.selected);
      panel.hidden=!node&&!viewState.unresolved;
      container.classList.toggle('map-has-selection',!panel.hidden);
      panel.setAttribute('aria-label',viewState.unresolved?'Unresolved imports':node?.kind==='external'?'External dependency details':'Selected island');
      container.querySelector('[data-map-action="unresolved"]').setAttribute('aria-pressed',String(viewState.unresolved));
      if(select)select.value=node?.id||'';
      if(viewState.unresolved){panel.innerHTML=unresolvedPanel();panel.scrollTop=0;return;}
      if(!node){panel.innerHTML='';return;}
      const isScope=node.id==='__scope__',inside=id=>!nodes.get(id)?.boundary;
      const grouped=(rows,key)=>{const groups=new Map();for(const edge of rows){if(!groups.has(edge[key]))groups.set(edge[key],{...edge,imports:[]});groups.get(edge[key]).imports.push(...edge.imports);}return [...groups.values()];};
      const outRows=allEdges.filter(e=>isScope?inside(e.from)&&!inside(e.to):e.from===node.id&&e.to!==node.id);
      const incomingRows=allEdges.filter(e=>isScope?!inside(e.from)&&inside(e.to):e.to===node.id&&e.from!==node.id);
      const out=isScope?grouped(outRows,'to'):outRows,incoming=isScope?grouped(incomingRows,'from'):incomingRows;
      const internal=allEdges.filter(e=>isScope?inside(e.from)&&inside(e.to):e.from===node.id&&e.to===node.id).flatMap(e=>e.imports);
      const detailFiles=node.boundary?(node.referenceFiles||[]):node.files;
      const missing=unresolved.filter(entry=>isScope||entry.from===node.id);
      const children=node.projectId&&!(local?.scope.approachId&&isScope)?config.projects.filter(p=>p.parentId===node.projectId):[];
      panel.innerHTML=`<div class="map-details-top"><span class="map-detail-eyebrow">${esc(categoryName(node))}</span><button type="button" data-map-action="clear" class="map-close" aria-label="Close island details">×</button></div><h2>${esc(node.label)}</h2>${node.description?`<p class="map-detail-description">${esc(node.description)}</p>`:''}
        ${node.kind==='mathlib'?'<p class="map-detail-note">The common foundation. These routes show Mathlib modules imported by this repository; Mathlib’s internal dependencies are not expanded.</p>':node.kind==='external'?'<p class="map-detail-note">The beacon leads to dependencies outside the repository. Their own imports are not expanded, and unresolved imports are listed separately.</p>':`<div class="map-detail-facts"><span>${plural(detailFiles.length,node.boundary?'referenced file':'file')}</span><span>${plural(out.length,'dependency destination')}</span></div>`}
        ${(node.notes||[]).map(note=>`<p class="map-detail-note">${esc(note)}</p>`).join('')}
        ${node.warnings.length?`<section class="map-warning"><strong>${warningIcon('imports')}ForMathlib import warning</strong><p>Only Mathlib and ForMathlib imports belong in this layer.</p>${node.warnings.map(issue=>`<div>${fileButton(issue.path)}<code>Line ${esc(issue.line)} · import ${esc(issue.module)}</code></div>`).join('')}</section>`:''}
        ${approachWarningDetails(node)}
        ${node.boundary&&node.scope?`<button type="button" class="map-open-project" data-map-enter="${esc(node.id)}">Enter project map <span>↗</span></button>`:''}
        ${node.projectId?`<button type="button" class="map-open-project" data-map-project="${esc(node.projectId)}">Open project and files <span>↗</span></button>`:''}
        ${children.length?`<details class="map-subprojects"><summary>${plural(children.length,'subproject')}</summary><div>${children.map(p=>`<button type="button" data-map-subproject="${esc(p.id)}">${esc(p.label)}<span>↗</span></button>`).join('')}</div></details>`:''}
        ${node.kind==='external'?externalEvidence(incoming):`<section class="map-detail-section"><h3>Uses <small>${out.length}</small></h3>${routeDetails(out,false)||`<p class="map-detail-empty">${node.kind==='mathlib'?'Mathlib’s own imports are outside this view.':missing.length?'No resolved imports to another destination. Unresolved imports are listed below.':'No direct imports to another destination in this scan.'}</p>`}</section>`}
        <section class="map-detail-section"><h3>Used by <small>${incoming.length}</small></h3>${routeDetails(incoming,true)||'<p class="map-detail-empty">No incoming imports from another island in this scan.</p>'}</section>
        ${missing.length?`<section class="map-detail-section map-unresolved-section"><h3>Unresolved imports <small>${missing.length}</small></h3><ul class="map-unresolved-list">${missing.map(unresolvedRow).join('')}</ul></section>`:''}
        ${internal.length?`<details class="map-internal-imports"><summary>${plural(internal.length,'import')} within this ${local?'map':'island'}</summary><ul>${internal.map(evidenceRow).join('')}</ul></details>`:''}
        ${detailFiles.length?`<details class="map-island-files"><summary>${node.boundary?'Referenced files':local?'Files in this map':'Files on this island'}</summary><ul>${detailFiles.map(f=>`<li>${fileButton(f.path)}<small>${esc(f.path)}</small></li>`).join('')}</ul></details>`:''}
        ${node.moduleNames?.length?`<details class="map-island-files"><summary>Imported modules</summary><ul>${node.moduleNames.map(m=>`<li><code>${esc(m)}</code></li>`).join('')}</ul></details>`:''}
        ${!node.files.length&&!node.boundary&&!['mathlib','external'].includes(node.kind)?'<p class="map-detail-empty">No scanned files are assigned here yet. This island preserves the configured project or category.</p>':''}
        ${isScope?`<p class="map-detail-scope">Only routes between visible entries are drawn on the map. These details include all imports${boundaryNodes.length>visibleBoundary.length?`, including ${boundaryNodes.length-visibleBoundary.length} further outside destinations`:''}.</p>`:''}
        <p class="map-detail-scope">Based on the current source scan. Imports describe file dependencies, not proof or build status.</p>`;
      panel.scrollTop=0;
    }
    function recenter(id) {
      const p=coords.get(id);if(!p)return;
      const bounds=chart.parentElement.getBoundingClientRect(), detail=panel.getBoundingClientRect();
      const sidePanel=!panel.hidden&&detail.top<bounds.top+50&&detail.left>bounds.left+100;
      const bottomPanel=!panel.hidden&&!sidePanel&&detail.top>bounds.top;
      const anchor=chart.createSVGPoint();
      anchor.x=bounds.left+(sidePanel?detail.left-bounds.left:bounds.width)/2;
      anchor.y=bounds.top+(bottomPanel?detail.top-bounds.top:bounds.height)/2;
      const matrix=chart.getScreenCTM(), position=matrix?anchor.matrixTransform(matrix.inverse()):{x:CX,y:cameraY};
      viewState.x=position.x-CX-viewState.zoom*(p.x-CX);
      viewState.y=position.y-cameraY-viewState.zoom*(p.y-cameraY);
      updateCamera();
    }
    function setExpanded(expanded) {
      viewState.expanded=expanded;map.classList.toggle('is-expanded',expanded);
      const button=container.querySelector('[data-map-action="expand"]');
      button.textContent=expanded?'Exit expanded map':'Expand map';
      button.setAttribute('aria-pressed',String(expanded));
    }
    function choose(id, navigate=false) {
      viewState.selected=id&&(nodes.has(id)||(local&&id==='__scope__'))?id:null;viewState.unresolved=false;hover=null;
      updatePanel();updateHighlight();
      if(navigate&&viewState.selected)recenter(viewState.selected);
    }
    function activate(id) {
      const node=nodes.get(id);if(!node)return;
      if(node.type==='file'){onFile?.(node.filePath);return;}
      if(node.boundary){choose(id,true);return;}
      const scope=node.scope||(!local&&node.projectId?{projectId:node.projectId,kind:node.kind}:null);
      if(scope){navigation.navigate(scope);return;}
      choose(id,true);
    }
    function zoom(factor) {viewState.zoom=Math.min(2.8,Math.max(.75,viewState.zoom*factor));updateCamera();}
    const listeners=[];
    function listen(target,type,callback,options) {target.addEventListener(type,callback,options);listeners.push(()=>target.removeEventListener(type,callback,options));}
    listen(container,'pointerover',event=>{const island=event.target.closest('[data-map-island]');if(island&&!dragging){hover=island.dataset.mapIsland;updateHighlight();}});
    listen(container,'pointerout',event=>{const island=event.target.closest('[data-map-island]');if(island&&!island.contains(event.relatedTarget)){hover=null;updateHighlight();}});
    listen(container,'focusin',event=>{const island=event.target.closest('[data-map-island]');if(island){hover=island.dataset.mapIsland;updateHighlight();}});
    listen(container,'focusout',event=>{if(event.target.closest('[data-map-island]')){hover=null;updateHighlight();}});
    listen(container,'click',event=>{
      const target=event.target.closest('[data-map-action],[data-map-island],[data-map-plan],[data-map-node],[data-map-file],[data-map-project],[data-map-breadcrumb],[data-map-subproject],[data-map-enter],[data-map-warning-project]');
      if(!target||dragged){dragged=false;return;}
      const action=target.dataset.mapAction;
      if(target.dataset.mapPlan)navigation.navigate({plannedId:target.dataset.mapPlan});
      else if(target.dataset.mapBreadcrumb!==undefined)navigation.navigate(local.breadcrumbs[Number(target.dataset.mapBreadcrumb)].scope);
      else if(target.dataset.mapEnter)navigation.navigate(nodes.get(target.dataset.mapEnter)?.scope||null);
      else if(target.dataset.mapWarningProject)navigation.navigate({projectId:target.dataset.mapWarningProject,kind:(viewState.selected==='__scope__'?scopeInfo:nodes.get(viewState.selected))?.kind||local?.scope.kind||'research'});
      else if(target.dataset.mapSubproject)navigation.navigate({projectId:target.dataset.mapSubproject,kind:nodes.get(viewState.selected)?.kind||local?.scope.kind||'research'});
      else if(action==='back')navigation.back();
      else if(action==='home')navigation.home();
      else if(action==='project-details')choose('__scope__');
      else if(action==='previous-page'||action==='next-page'){viewState.page+=action==='next-page'?1:-1;viewState.selected=null;viewState.zoom=1;viewState.x=0;viewState.y=0;navigation.refresh();}
      else if(action==='zoom-in')zoom(1.22);
      else if(action==='zoom-out')zoom(1/1.22);
      else if(action==='expand')setExpanded(!viewState.expanded);
      else if(action==='unresolved'){viewState.unresolved=!viewState.unresolved;viewState.selected=null;hover=null;updatePanel();updateHighlight();}
      else if(action==='reset'){viewState.zoom=1;viewState.x=0;viewState.y=0;updateCamera();choose(null);}
      else if(action==='clear')choose(null);
      else if(target.dataset.mapFile)onFile?.(target.dataset.mapFile);
      else if(target.dataset.mapProject)onProject?.(target.dataset.mapProject);
      else activate(target.dataset.mapIsland||target.dataset.mapNode);
    });
    if(select)listen(select,'change',()=>activate(select.value));
    const search=container.querySelector('[data-map-search]');
    if(search)listen(search,'input',()=>{const position=search.selectionStart;viewState.query=search.value;viewState.page=0;viewState.selected=null;viewState.zoom=1;viewState.x=0;viewState.y=0;navigation.refresh();const next=container.querySelector('[data-map-search]');next?.focus();if(position!==null&&next&&['text','search'].includes(next.type))next.setSelectionRange(position,position);});
    listen(container,'keydown',event=>{
      const island=event.target.closest('[data-map-island],[data-map-plan]');
      if(island&&(event.key==='Enter'||event.key===' ')){event.preventDefault();if(island.dataset.mapPlan)navigation.navigate({plannedId:island.dataset.mapPlan});else activate(island.dataset.mapIsland);}
      else if(event.key==='Escape'){if(viewState.expanded)setExpanded(false);else choose(null);}
    });
    listen(chart,'pointerdown',event=>{
      if(event.button!==0||event.target.closest('[data-map-island],[data-map-plan]'))return;
      dragging={x:event.clientX,y:event.clientY,startX:viewState.x,startY:viewState.y};dragged=false;
      chart.setPointerCapture?.(event.pointerId);chart.classList.add('is-dragging');
    });
    listen(chart,'pointermove',event=>{
      if(!dragging)return;
      const rect=chart.getBoundingClientRect(),scale=Math.min(rect.width/frameWidth,rect.height/frameHeight);
      const dx=event.clientX-dragging.x,dy=event.clientY-dragging.y;
      if(Math.abs(dx)+Math.abs(dy)>4)dragged=true;
      viewState.x=dragging.startX+dx/scale;viewState.y=dragging.startY+dy/scale;updateCamera();
    });
    const release=()=>{dragging=null;chart.classList.remove('is-dragging');};
    listen(chart,'pointerup',release);listen(chart,'pointercancel',release);
    updateCamera();updatePanel();updateHighlight();
    return ()=>{fog.dispose();if(cameraFrame)root.cancelAnimationFrame(cameraFrame);listeners.forEach(remove=>remove());};
  }
  root.XYinMap={mount};
})(typeof window==='undefined'?globalThis:window);
