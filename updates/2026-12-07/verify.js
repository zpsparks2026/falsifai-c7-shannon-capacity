// Standalone finite mathematical replay; standard-library Node.js.
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),cp=require('node:child_process'),assert=require('node:assert/strict');
const rootDir=path.resolve(__dirname,'../..'),upstream=path.join(rootDir,'upstream');
const cert=path.join(__dirname,'certificate.json'),C=JSON.parse(fs.readFileSync(cert,'utf8'));
const pins={
  "data/bpz_seed.json": "fc10630c2b33803fbac4987fb3d195cfa0c7af308e1cc46a66a0f39e74fdc5e8",
  "data/rules.json": "074adea9b28907e5a14cb40a1f7f34509e6c0a99d103ad915cd8c6044e479e80",
  "data/exchanges.txt": "6c51c1bb85045e7afb575f1d570ea9e13ac52211375a646f854b645b3c9be131",
  "data/rectangles.json.gz": "3ce42a57757da666b9ed07b705b023d28907be6bf02f97636f247e7f3092055c",
  "data/side_codes.json.gz": "f2ea7024449d3ead04400230b39c5fbca54c667844a1a52c4d360a3e3e392db1",
  "data/claim.json": "7d3d4a30d56e071bd94c92d88be528515a4880f48fcc04b4ade5827e719ef2bb"
};
const digest=f=>crypto.createHash('sha256').update(fs.readFileSync(f)).digest('hex');
for(const [f,h] of Object.entries(pins))assert.equal(digest(path.join(upstream,f)),h,'upstream pin '+f);
assert.equal(digest(cert),'e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1');
assert.equal(C.format,'c7-variable-rectangles-700-v1');
assert.equal(C.dimension,700);
assert.equal(C.root,'3.258840746644975107662540776574');
assert.equal(C.baseline,'139378678161971059967675261832239817126670529101908245059609827825387180764420383823055704139298072243481842610504634345211140125629595331950800569860620421996017739755334218768127868414410541230027650001257732904130663432842096168903815137604072855485570818126666152335625793756831656220570823898539667158445940317896968925225688928299189061359434702168851521');
function run(script,args){return JSON.parse(cp.execFileSync(process.execPath,[script,...args],{encoding:'utf8',maxBuffer:32*1024*1024}));}
const foundation=run(path.join(rootDir,'foundation_replay.js'),[upstream]);assert.deepEqual(foundation.tenSide,[134753,27512]);
const side=run(path.join(__dirname,'check_variable.js'),[upstream,cert]);assert.equal(side.root,C.root);assert.equal(side.pointPairs,791484);assert.equal(side.sidePairs,111335556);
assert.equal(C.factors.length+8,88);
const outer=run(path.join(rootDir,'verify_outer.js'),[upstream,cert]);assert.equal(outer.M,C.M);assert.equal(outer.root,C.root);assert.equal(outer.dimension,700);assert.equal(outer.rectangles,22001);assert.equal(outer.tailChecks,379320);assert.equal(outer.allPairs,242011000);assert.equal(outer.unresolved,4571);
assert(BigInt(C.M)>BigInt(C.baseline));const q=BigInt(C.root.replace('.','')),M=BigInt(C.M),s=10n**21000n;
assert(q**700n<M*s&&M*s<(q+1n)**700n);
console.log(JSON.stringify({dimension:700,M:C.M,strictLowerEndpoint:C.root,physicalPairs:side.pointPairs,sidePairs:side.sidePairs,terminalPairs:outer.allPairs,tailChecks:outer.tailChecks,upstreamPinsPassed:true,scope:'Finite computational replay using published composition lemmas; not formal theorem certification.'},null,2));
