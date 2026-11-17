'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const vm=require('node:vm');
const source=fs.readFileSync(path.join(__dirname,'web/map.js'),'utf8');
const start=source.indexOf('  function placeTreasureNotes('),end=source.indexOf('  function renderTreasureMap(',start);
const place=vm.runInNewContext(`${source.slice(start,end)}placeTreasureNotes`);
const overlaps=(a,b)=>a.left<b.right&&a.right>b.left&&a.top<b.bottom&&a.bottom>b.top;
const within=(a,b)=>{assert.ok(a.left>=b.left&&a.top>=b.top);assert.ok(a.right<=b.right&&a.bottom<=b.bottom);assert.ok(a.width>0&&a.height>0);};

test('floating notes remain in the visible desktop chart and avoid the selected port',()=>{
  const bounds={left:0,top:0,right:1160,bottom:470};
  const ports=[{left:90,top:210,right:340,bottom:385},{left:450,top:48,right:700,bottom:225},{left:810,top:205,right:1060,bottom:380}];
  ports.forEach((port,i)=>{const panel=place(bounds,ports,i);within(panel,bounds);assert.equal(overlaps(panel,port),false);});
});

test('a narrow chart uses the space above or below its selected port',()=>{
  const bounds={left:0,top:0,right:320,bottom:510};
  const ports=[{left:15,top:18,right:175,bottom:188},{left:140,top:174,right:300,bottom:346},{left:19,top:329,right:179,bottom:499}];
  ports.forEach((port,i)=>{const panel=place(bounds,ports,i);within(panel,bounds);assert.equal(overlaps(panel,port),false);assert.ok(panel.height>=100);});
});

test('notes use the visible slice when the chart has been scrolled',()=>{
  const bounds={left:0,top:180,right:320,bottom:620};
  const ports=[{left:20,top:30,right:180,bottom:200},{left:140,top:220,right:300,bottom:390},{left:20,top:420,right:180,bottom:590}];
  const panel=place(bounds,ports,2);within(panel,bounds);assert.equal(overlaps(panel,ports[2]),false);
});

test('a very short visible slice still keeps the close header within the chart',()=>{
  const bounds={left:20,top:400,right:300,bottom:470};
  const panel=place(bounds,[{left:90,top:350,right:240,bottom:470}],0);
  within(panel,bounds);assert.ok(panel.height>=44);
});

test('placement is deterministic and leaves chart geometry unchanged',()=>{
  const bounds={left:0,top:0,right:680,bottom:400},ports=[{left:50,top:160,right:260,bottom:350}];
  const before=JSON.stringify({bounds,ports});
  assert.deepEqual(place(bounds,ports,0),place(bounds,ports,0));
  assert.equal(JSON.stringify({bounds,ports}),before);
});
