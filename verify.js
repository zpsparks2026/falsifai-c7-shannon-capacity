// Public mathematical replay wrapper; standard-library Node.js.
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),cp=require('node:child_process'),assert=require('node:assert/strict');
const upstream=path.resolve(process.argv[2]||path.join(__dirname,'upstream'));
const cert=path.join(__dirname,'certificate.json'),C=JSON.parse(fs.readFileSync(cert,'utf8'));
const pins={
  "data/bpz_seed.json": "fc10630c2b33803fbac4987fb3d195cfa0c7af308e1cc46a66a0f39e74fdc5e8",
  "data/rules.json": "074adea9b28907e5a14cb40a1f7f34509e6c0a99d103ad915cd8c6044e479e80",
  "data/exchanges.txt": "6c51c1bb85045e7afb575f1d570ea9e13ac52211375a646f854b645b3c9be131",
  "data/rectangles.json.gz": "3ce42a57757da666b9ed07b705b023d28907be6bf02f97636f247e7f3092055c",
  "data/side_codes.json.gz": "f2ea7024449d3ead04400230b39c5fbca54c667844a1a52c4d360a3e3e392db1",
  "data/claim.json": "7d3d4a30d56e071bd94c92d88be528515a4880f48fcc04b4ade5827e719ef2bb"
};
for(const [f,h] of Object.entries(pins))assert.equal(crypto.createHash('sha256').update(fs.readFileSync(path.join(upstream,f))).digest('hex'),h,'upstream pin '+f);
assert.equal(C.dimension,700);assert.equal(C.upstreamCommit,'49bbfc1cb79f2ab570b1b6644fefd1facd610851');
function run(script,args){return JSON.parse(cp.execFileSync(process.execPath,[path.join(__dirname,script),...args],{encoding:'utf8',maxBuffer:32*1024*1024}));}
const foundation=run('foundation_replay.js',[upstream]);assert.deepEqual(foundation.tenSide,[134753,27512]);
const side=run('check_independent.js',[upstream,cert]);assert.equal(side.root,C.root);assert.equal(side.pointPairs,429558);assert.equal(side.sidePairs,110168669);
const upstreamClaim=JSON.parse(fs.readFileSync(path.join(upstream,'data/claim.json'),'utf8'));assert.equal(C.baseline,upstreamClaim.M);
const outer=run('verify_outer.js',[upstream,cert]);assert.equal(outer.M,C.M);assert.equal(outer.root,C.root);assert.equal(outer.dimension,700);assert.equal(outer.rectangles,22001);assert.equal(outer.tailChecks,379320);assert.equal(outer.allPairs,242011000);assert.equal(outer.unresolved,4571);
assert(BigInt(C.M)>BigInt(C.baseline));const q=BigInt(C.root.replace('.','')),M=BigInt(C.M),s=10n**21000n;
assert(q**700n<M*s&&M*s<(q+1n)**700n);
console.log(JSON.stringify({dimension:700,M:C.M,strictLowerEndpoint:C.root,physicalPairs:side.pointPairs,sidePairs:side.sidePairs,terminalPairs:242011000,tailChecks:outer.tailChecks,upstreamPinsPassed:true,scope:'Finite computational replay using published composition lemmas; not formal theorem certification.'},null,2));
