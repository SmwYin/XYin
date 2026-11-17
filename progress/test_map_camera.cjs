'use strict';

const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const vm=require('node:vm');
const source=fs.readFileSync(path.join(__dirname,'web/map.js'),'utf8');
const start=source.indexOf('  function fogView('),end=source.indexOf('  function mountFog(');
assert.ok(start>=0&&end>start);
const fogView=vm.runInNewContext(`const FOG_WIDTH=1600,FOG_HEIGHT=1000;${source.slice(start,end)}fogView`);
const near=(actual,expected)=>assert.ok(Math.abs(actual-expected)<1e-8,`${actual} differs from ${expected}`);
const world={frameWidth:1660,frameHeight:1250,chartHeight:1080,cameraY:525};
const local={frameWidth:1460,frameHeight:600,chartHeight:600,cameraY:300};

for(const [name,width,height,dimensions] of [
  ['wide main map',1220,560,world],['tall main map',540,760,world],['internal project map',900,430,local],
]) {
  test(`${name}: clouds and SVG landmarks move by the same screen distance`,()=>{
    const initial=fogView(width,height,dimensions,{x:0,y:0,zoom:1});
    const svgScale=Math.min(width/dimensions.frameWidth,height/dimensions.frameHeight);
    for(const zoom of [.75,1,2.8]) {
      const before=fogView(width,height,dimensions,{x:0,y:0,zoom});
      const after=fogView(width,height,dimensions,{x:417,y:-263,zoom});
      near(after.x-before.x,417*svgScale);near(after.y-before.y,-263*svgScale);
      near(after.tileWidth/initial.tileWidth,zoom);near(after.tileHeight/initial.tileHeight,zoom);
      // The cloud pixel under the SVG camera anchor stays there when zooming.
      near(before.x+(initial.anchorX-initial.x)*zoom,initial.anchorX);
      near(before.y+(initial.anchorY-initial.y)*zoom,initial.anchorY);
      assert.ok(after.padding>24*after.scale,'buffer covers both drifting sheets');
    }
  });
}

test('large drags retain absolute cloud position instead of clamping or resetting it',()=>{
  const a=fogView(1200,560,world,{x:0,y:0,zoom:.75});
  const b=fogView(1200,560,world,{x:-100000,y:80000,zoom:.75});
  near(b.x-a.x,-100000*560/1250);near(b.y-a.y,80000*560/1250);
});
