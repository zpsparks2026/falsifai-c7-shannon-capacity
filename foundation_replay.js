// Mathematical foundation replay.
const fs=require('node:fs'),path=require('node:path');
function audit(seed,rules,exchange){
 function req(x,s){if(!x)throw Error(s)}
 const d=x=>[0,1,2,3,4].map(i=>Math.floor(x/7**i)%7),mod=x=>(x+7)%7,enc=x=>x.reduce((s,a,i)=>s+a*7**i,0),memo=new Map();
 function ball(x){if(memo.has(x))return memo.get(x);let p=[0];for(const [i,a] of d(x).entries())p=p.flatMap(s=>[-1,0,1].map(v=>s+mod(a+v)*7**i));memo.set(x,p);return p}
 function near(s){let a=new Set;for(let x of s)for(let y of ball(x))a.add(y);return a}
 function unique(xs){return new Set(xs).size===xs.length&&xs.every(x=>Number.isInteger(x)&&x>=0&&x<16807)}
 function indep(xs){if(!unique(xs))return false;let s=new Set(xs);return xs.every(x=>ball(x).every(y=>x===y||!s.has(y)))}
 const {I0,X,PH,PV,private_pairs:pairs}=seed;
 req([I0.length,X.length,PH.length,PV.length,pairs.length].join()==="367,367,8,8,8","base sizes");
 for(let s of [I0,X,PH,PV])req(indep(s),"base independence");
 let main=new Set(I0),h=new Set(PH),v=new Set(PV),ends=new Set(pairs.flat());req(ends.size===16&&PH.every(x=>!v.has(x))&&[...h,...v].every(x=>ends.has(x)),"transversal endpoints");
 for(let [a,b] of pairs){req(main.has(a)&&!main.has(b)&&ball(b).filter(y=>main.has(y)).join()===String(a),"private neighbor");req(h.has(a)!==h.has(b),"transversal")}
 let O=pairs.map(p=>p[0]),o=new Set(O),hn=near(PH),vn=near(PV);
 req(X.every(x=>!hn.has(x)||!vn.has(x)),"auxiliary double neighborhood");
 let D=X.filter(x=>hn.has(x)),A=X.filter(x=>vn.has(x)),N=X.filter(x=>!hn.has(x)&&!vn.has(x)),B=I0.filter(x=>!o.has(x)),sets={B,N,A,D,O,H:PH,V:PV};
 req(Object.values(sets).map(x=>x.length).join()==="359,322,19,26,8,8,8","physical regions");
 const edges="BO BH BV NA ND NO NH NV AD AH DV".split(" "),rel=new Set(edges.flatMap(e=>[e,e[1]+e[0]])),ne=Object.fromEntries(Object.entries(sets).map(([a,s])=>[a,near(s)]));
 for(let [a,b] of rel)req(sets[b].every(x=>!ne[a].has(x)),"base relation");
 const sep=(x,y)=>[...x].some((a,i)=>rel.has(a+y[i]));
 let ruleChecks=0;for(let [key,arity] of [["S2a",2],["S3b",3]]){
  const rule=rules[key];for(let [a,words] of Object.entries(rule)){req(new Set(words).size===words.length&&words.every(x=>x.length===arity&&[...x].every(y=>sets[y])),"rule word");for(let i=0;i<words.length;i++)for(let j=0;j<i;j++){req(sep(words[i],words[j]),"internal rule");ruleChecks++}}
  for(let [a,b] of edges)for(let x of rule[a])for(let y of rule[b]){req(sep(x,y),"cross rule");ruleChecks++}
 }
 const terminal=rules.K4a;req(terminal.length===49&&new Set(terminal).size===49&&terminal.every(w=>w.length===4&&[...w].every(x=>sets[x])),"terminal");
 for(let i=0;i<terminal.length;i++)for(let j=0;j<i;j++){req(sep(terminal[i],terminal[j]),"K4a pair");ruleChecks++}
 function T(x){let[a,b,c,d,e]=digs(x);return enc([mod(2-b),d,a,mod(2-c),e])}
 const digs=d,trans=Object.fromEntries(Object.entries(sets).map(([a,x])=>[a,x.map(T)]));
 const row=rules.S2a.B.concat(rules.S2a.O),core=new Map;
 for(let i=0;i<row.length;i++)for(let j=0;j<i;j++)req(sep(row[i],row[j]),"ten core separation");
 let n=0;for(let [a,b] of row)for(let x of trans[a]){if(!core.has(x))core.set(x,new Set);for(let y of trans[b]){req(!core.get(x).has(y),"ten duplicate");core.get(x).add(y);n++}}
 req(n===134753,"ten size");
 let drop=[],add=[],seen=new Set;for(let l of exchange.split(/\r?\n/)){l=l.trim();if(!l||l.startsWith("#"))continue;let [s,x,y]=l.split(/\s+/);x=+x;y=+y;req((s==="-"||s==="+")&&unique([x])&&unique([y]),"exchange row");let key=s+":"+x+","+y;req(!seen.has(key),"exchange duplicate");seen.add(key);(s==="-"?drop:add).push([x,y])}
 req(drop.length===272&&add.length===272,"exchange counts");
 for(let [x,y] of add)req(!core.get(x)?.has(y),"new point in original");
 for(let [x,y] of drop)req(core.get(x)?.delete(y),"missing dropped point");
 let fiberChecks=0;for(let [x,y] of add){let b=ball(y);for(let a of ball(x)){let set=core.get(a);if(set)for(let w of b){req(!set.has(w),"inserted ten point conflict");fiberChecks++}}if(!core.has(x))core.set(x,new Set);core.get(x).add(y)}
 let J=0,Q=0;const even=ne.N,odd=new Set([...ne.A,...ne.D]);for(let [x,s] of core)for(let y of s){J++;if(!((even.has(x)&&even.has(y))||(odd.has(x)&&odd.has(y))))Q++}
 req(J===134753&&Q===27512,"ten side parity counts");
 return {seedSizes:Object.fromEntries(Object.entries(sets).map(([a,v])=>[a,v.length])),privatePairs:8,baseRuleAndTerminalChecks:ruleChecks,tenCore:134753,removed:drop.length,inserted:add.length,tenExchangeFiberChecks:fiberChecks,tenSide:[J,Q],scope:"Independent finite replay of pinned base, S2a/S3b/K4a rule obligations, and unchanged exchanged ten-dimensional side; published general composition lemmas not formally proved."}
}
const base=process.argv[2],load=p=>fs.readFileSync(path.join(base,p),'utf8');console.log(JSON.stringify(audit(JSON.parse(load('data/bpz_seed.json')),JSON.parse(load('data/rules.json')),load('data/exchanges.txt')),null,2));
