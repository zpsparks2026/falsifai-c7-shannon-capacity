#!/usr/bin/env node
// Candidate preflight: run after generate_terminal_kernel.py and dependency fetch.
// Check reachable project and pinned ShannonBounds module headers; no proof acceptance claimed.
const fs = require("node:fs"), path = require("node:path"), crypto = require("node:crypto");
const pinned = {
  "ShannonBounds.Layered": "9666aed76b94faadc6d5e46e37814e5961be464f",
  "ShannonBounds.Lift": "f280cad77f7964f9ca0c9a7eb7dd66482eb40647",
  "ShannonBounds.Defs": "28dc8aaac8156d6f555b37c96978efd3d047d8e0",
  "ShannonBounds.Decimal": "b94f4f911d1b63851c52cca563ac2d25ad63b9b0"
};
function headerImports(source) {
  let depth=0;
  const imports=[];
  for(const raw of source.split("\n")){
    let line="";
    for(let i=0;i<raw.length;){
      if(raw.startsWith("/-",i)){depth++;i+=2;continue;}
      if(depth&&raw.startsWith("-/",i)){depth--;i+=2;continue;}
      if(depth){i++;continue;}
      if(raw.startsWith("--",i))break;
      line+=raw[i++];
    }
    line=line.trim();
    if(!line||line==="module"||line==="prelude")continue;
    if(!/^(?:(?:public|meta)\s+)*import\b/.test(line))break;
    const m=line.match(/^(?:(?:public|meta)\s+)*import\s+([A-Za-z_][A-Za-z0-9_.]*(?:\s+[A-Za-z_][A-Za-z0-9_.]*)*)\s*$/);
    if(!m)throw Error("unexpected import header syntax: "+line);
    imports.push(...m[1].split(/\s+/));
  }
  if(depth)throw Error("unterminated header block comment");
  return imports;
}
function audit(read, pinned, root="FalsifaiC7.GeneratedTerminal.Final") {
  const modules={},visited=new Set(),external=new Set();
  function visit(name) {
    if(visited.has(name))return;
    visited.add(name);
    if(/^(Mathlib|Init|Lean|Std)(\.|$)/.test(name)){external.add(name);return;}
    if(!name.startsWith("FalsifaiC7.")&&!Object.hasOwn(pinned,name))throw Error("unapproved terminal import: "+name);
    const {content,sha}=read(name);
    if(typeof content!=="string"||!content.length||!sha)throw Error("missing module bytes: "+name);
    if(Object.hasOwn(pinned,name)&&sha!==pinned[name])throw Error("pinned dependency blob mismatch: "+name);
    const imports=headerImports(content);
    modules[name]={sha,imports};
    for(const dep of imports)visit(dep);
  }
  visit(root);
  return {root,modules,external:[...external].sort(),pinnedScalarModulesExcluded:true};
}
function read(name) {
  const root = name.startsWith("ShannonBounds.") ? ".lake/packages/ShannonBounds" : ".";
  const file = path.join(root,...name.split("."))+".lean";
  const bytes=fs.readFileSync(file);
  const sha=crypto.createHash("sha1").update(Buffer.from("blob "+bytes.length+"\\0".replace("\\0","\0"))).update(bytes).digest("hex");
  return {content:bytes.toString("utf8"),sha};
}
if(require.main===module)console.log(JSON.stringify(audit(read,pinned),null,2));
module.exports={headerImports,audit,pinned};
