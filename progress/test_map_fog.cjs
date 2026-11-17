'use strict';

const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const vm=require('node:vm');
const zlib=require('node:zlib');
const crypto=require('node:crypto');
const source=fs.readFileSync(path.join(__dirname,'web/map.js'),'utf8');
const start=source.indexOf('  let fogArtworkCache'),end=source.indexOf('  function mountFog(');
assert.ok(start>=0&&end>start,'fog helpers remain available for isolated tests');

function assets() {
  const context={};context.window=context;
  vm.runInNewContext(fs.readFileSync(path.join(__dirname,'web/fog-assets.js'),'utf8'),context);
  return context.XYinFogAssets;
}

function harness(compact=true) {
  const images=[],mediaQueries=[],forbidden=[];
  const deny=name=>{forbidden.push(name);throw new Error(`Unexpected ${name} on the compact renderer`);};
  class Image {
    constructor() {
      images.push(this);
      this.finished=new Promise((resolve,reject)=>{this.resolveDecode=resolve;this.rejectDecode=reject;});
      // An onload-based loader need not use decode().
      this.finished.catch(()=>{});
    }
    set src(value) {assert.match(value,/^data:image\/png;base64,/);this.url=value;}
    get src() {return this.url;}
    decode() {return this.finished;}
    succeed() {this.width=this.naturalWidth=864;this.height=this.naturalHeight=564;this.complete=true;this.resolveDecode();this.onload?.();}
    fail() {this.rejectDecode(new Error('PNG decoding failed'));this.onerror?.(new Error('PNG decoding failed'));}
  }
  const root={XYinFogAssets:assets(),matchMedia:query=>{mediaQueries.push(query);return {matches:compact};},Image};
  const context={root,Image,document:{createElement:()=>deny('source canvas')},URL:{createObjectURL:()=>deny('SVG Blob URL')},Blob:class {constructor(){deny('SVG Blob');}}};
  const api=vm.runInNewContext(`${source.slice(start,end)}\n({fogDisplaySize,loadFogAssets,fogBitmaps,fogField,forbidSvg(){fogArtwork=()=>{throw new Error('Compact fog generated SVG artwork');};rasteriseFogLayer=()=>{throw new Error('Compact fog rasterised SVG');};}})`,context);
  return {api,images,mediaQueries,forbidden,root};
}

const flush=()=>new Promise(resolve=>setImmediate(resolve));

function checkPng(png) {
  assert.deepEqual(png.subarray(0,8),Buffer.from([137,80,78,71,13,10,26,10]));
  const chunks=[],idat=[];let offset=8,ended=false;
  while(offset<png.length) {
    assert.ok(offset+12<=png.length,'PNG has a truncated chunk header or CRC');
    const length=png.readUInt32BE(offset),type=png.toString('ascii',offset+4,offset+8),end=offset+length+12;
    assert.ok(end<=png.length,`PNG ${type} chunk is truncated`);
    let crc=0xffffffff;
    for(const byte of png.subarray(offset+4,end-4)) {
      crc^=byte;
      for(let bit=0;bit<8;bit++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);
    }
    assert.equal((crc^0xffffffff)>>>0,png.readUInt32BE(end-4),`PNG ${type} CRC mismatch`);
    if(type==='IHDR'){assert.equal(chunks.length,0);assert.equal(length,13);}
    if(type==='IDAT')idat.push(png.subarray(offset+8,end-4));
    chunks.push(type);offset=end;
    if(type==='IEND') {
      assert.equal(length,0);assert.equal(offset,png.length,'PNG contains bytes after IEND');
      ended=true;break;
    }
  }
  assert.equal(chunks[0],'IHDR');assert.ok(ended,'PNG is missing IEND');
  assert.equal(png.readUInt32BE(16),864);assert.equal(png.readUInt32BE(20),564);
  assert.equal(png[24],8,'expected 8-bit cloud artwork');
  assert.equal(png[25],6,'expected RGBA cloud artwork');
  assert.deepEqual([...png.subarray(26,29)],[0,0,0],'expected standard compression, filtering and non-interlaced rows');
  assert.ok(idat.length,'PNG has no image data');
  const rowBytes=864*4+1,expected=rowBytes*564;
  const rows=zlib.inflateSync(Buffer.concat(idat),{maxOutputLength:expected});
  assert.equal(rows.length,expected,'PNG image data does not contain all scanlines');
  for(let row=0;row<564;row++)assert.ok(rows[row*rowBytes]<=4,'invalid PNG scanline filter');
}

test('embedded cloud assets are complete, decodable bounded PNGs with the expected padded dimensions',()=>{
  const artwork=assets();
  assert.equal(artwork.density,.5);
  assert.equal(artwork.layers.length,3);
  for(const uri of artwork.layers) {
    assert.match(uri,/^data:image\/png;base64,/);
    const png=Buffer.from(uri.split(',')[1],'base64');
    checkPng(png);
    // Header-only validation missed a real transport truncation of these assets.
    assert.throws(()=>checkPng(png.subarray(0,Math.floor(png.length/2))),/truncated|missing IEND/);
    assert.throws(()=>checkPng(png.subarray(0,-12)),/missing IEND/);
  }
});

test('pre-rendered cloud assets match the current seeded SVG artwork',()=>{
  const section=(from,to)=>{
    const begin=source.indexOf(from),finish=source.indexOf(to,begin);
    assert.ok(begin>=0&&finish>begin,`missing artwork section ${from}`);
    return source.slice(begin,finish);
  };
  // Match bake_fog.cjs: compare generated shapes/colours, not unrelated source formatting.
  const artwork=vm.runInNewContext(`${section('  const hash =','  const palettes =')}\nlet fogArtworkCache=null;\n${section('  function fogArtwork()','  function fogField()')}\nfogArtwork()`);
  const expected=crypto.createHash('sha256').update(JSON.stringify(artwork)).digest('hex');
  assert.equal(assets().artworkHash,expected,'Cloud artwork changed; rebake fog-assets.js and regenerate index.html');
});

for(const compact of [true,false]) {
  test(`${compact?'compact':'desktop'} display buffers respect their pixel budget after integer rounding`,()=>{
    const {api}=harness(compact);
    const cases=[
      [390,530,20,3],[375,667,64,3],[390,2500,193,3],
      [1920,1080,128,2],[8192,8192,1000,4],[100000,320,1,4],
      [980,746,89,3],[999.1,1000.3,9.7,2.25],[1,1,0,1],
    ];
    // Fractional CSS dimensions expose ceil() overruns at an exact pixel cap.
    for(let i=1;i<=200;i++)cases.push([317.13+i*37.19,211.7+i*19.31,(i%23)*7.27,1+(i%7)*.5]);
    for(const [width,height,padding,ratio] of cases) {
      const size=api.fogDisplaySize(width,height,padding,ratio,compact);
      assert.equal(size.bufferWidth,width+padding*2);
      assert.equal(size.bufferHeight,height+padding*2);
      assert.ok(Number.isInteger(size.pixelsX)&&size.pixelsX>0);
      assert.ok(Number.isInteger(size.pixelsY)&&size.pixelsY>0);
      const pixels=size.pixelsX*size.pixelsY;
      assert.ok(compact?pixels*3<=3000000:pixels<=4000000,`${width}×${height} + ${padding} padding exceeds the ${compact?'total mobile':'desktop layer'} budget: ${pixels}`);
    }
  });
}

test('compact fog starts with lightweight haze and never generates the filtered SVG fallback',()=>{
  const {api,mediaQueries,forbidden}=harness();
  api.forbidSvg();
  const html=api.fogField();
  assert.ok(mediaQueries.includes('(any-pointer: coarse), (max-width: 700px)'));
  assert.match(html,/class="map-fog-field"/);
  assert.match(html,/data-fog-renderer="loading"/);
  assert.doesNotMatch(html,/<svg\b|<filter\b|<canvas\b/);
  assert.deepEqual(forbidden,[]);
});

test('compact source images decode sequentially and share one pending and completed cache',async()=>{
  const {api,images,forbidden,root}=harness();
  api.forbidSvg();
  const first=api.loadFogAssets(),second=api.loadFogAssets(),fromRenderer=api.fogBitmaps(2);
  assert.equal(first,second,'concurrent callers share a single decoding promise');
  await flush();
  for(let i=0;i<3;i++) {
    assert.equal(images.length,i+1,'only one undecoded image is allocated at a time');
    assert.equal(images[i].src,root.XYinFogAssets.layers[i]);
    images[i].succeed();await flush();
  }
  const cache=await first;
  assert.equal(cache,await second);
  assert.equal(cache,await fromRenderer);
  assert.equal(cache.density,.5,'phone DPR must not trigger larger source generation');
  assert.equal(cache.canvases.length,3);
  cache.canvases.forEach((image,i)=>assert.equal(image,images[i],'use the decoded image directly, without a source canvas copy'));
  assert.equal(await api.loadFogAssets(),cache);
  assert.equal(await api.fogBitmaps(2),cache);
  assert.equal(images.length,3,'remounts reuse the completed source images');
  assert.deepEqual(forbidden,[]);
});

test('a failed PNG decode rejects without invoking SVG rendering or decoding later layers',async()=>{
  const {api,images,forbidden}=harness();
  api.forbidSvg();
  const pending=api.fogBitmaps(2),rejected=assert.rejects(pending);
  await flush();assert.equal(images.length,1);
  images[0].fail();await rejected;await flush();
  assert.equal(images.length,1);
  assert.deepEqual(forbidden,[]);
});
