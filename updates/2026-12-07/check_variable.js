// Variable-row adaptation of Zach Sparks' MIT physical-factor/side checker; see ../../licenses/Sparks-MIT.txt and ../../ATTRIBUTION.md.
const fs=require('node:fs'),zlib=require('node:zlib'),path=require('node:path');
function independent(r,code,b){
 const N=16807,L="BNADOHVZ",coords=Array.from({length:N},(_,x)=>Array.from({length:5},(_,i)=>Math.floor(x/7**i)%7)),check=(v,m)=>{if(!v)throw Error(m)};
 const near=s=>{let z=new Uint8Array(N);for(let x of s){let a=coords[x],q=[0];for(let i=0;i<5;i++)q=q.flatMap(p=>[-1,0,1].map(t=>p+((a[i]+t+7)%7)*7**i));for(let p of q)z[p]=1}return z};
 const h=near(b.PH),v=near(b.PV),O=b.private_pairs.map(x=>x[0]),os=new Set(O),N0=b.X.filter(x=>!h[x]&&!v[x]),D=b.X.filter(x=>h[x]),A=b.X.filter(x=>v[x]),Z=N0.filter(x=>x!==4092&&x!==15643).concat([6494,15685]),F=[b.I0.filter(x=>!os.has(x)),N0,A,D,O,b.PH,b.PV,Z,...r.factors];
 check(r.format==='c7-variable-rectangles-700-v1'&&r.dimension===700&&r.parent_sha256==='3aa1f36224fde842e3fcc11080e424b014ba68ab3d62e0e1eefe14c721a5b854','explicit envelope');let pointPairs=0;for(let f of F){check(new Set(f).size===f.length&&f.every(x=>Number.isInteger(x)&&x>=0&&x<N),"factor range");for(let i=0;i<f.length;i++)for(let j=0;j<i;j++){pointPairs++;check(coords[f[i]].some((v,k)=>{let d=(v-coords[f[j]][k]+7)%7;return d>=2&&d<=5}),"factor pair")}}
 const ne=F.map(near),S=ne.map(a=>F.map(f=>f.every(x=>!a[x])));for(let i=0;i<F.length;i++)for(let j=0;j<F.length;j++)check(S[i][j]===S[j][i],"symmetry");
 const even=ne[1],odd=near(A.concat(D)),hist=F.map(f=>{let h=[0,0,0,0];for(let x of f){let [a,b,c,d,e]=coords[x],y=a+7*((2-c+7)%7)+49*e+343*b+2401*((2-d+7)%7);h[even[y]+2*odd[y]]++}return h}),W=hist.map(([z,e,o,t])=>[z+e+o+t,e+o+t,e+o,e-o].map(BigInt));
 let report={},pairs=0;const small={};
 check(r.sideCounts['2'][0]==='134753'&&r.sideCounts['2'][1]==='27512','unchanged ten-side counts');for(let k=3;k<=9;k++){let rows=r.rows[String(k)],n=rows.length;check(n>0&&n<=code[k].length+800&&rows.every(w=>Array.isArray(w)&&w.length===k&&w.every(a=>Number.isInteger(a)&&a>=0&&a<F.length)),"variable side rows");check(new Set(rows.map(w=>w.join(","))).size===n,"duplicate row");
  let cols=Array.from({length:k},()=>F.map(()=>0n)),bits=rows.map((_,i)=>1n<<BigInt(i));rows.forEach((row,i)=>row.forEach((a,j)=>cols[j][a]|=bits[i]));
  let con=cols.map(c=>F.map((_,a)=>c.reduce((m,z,i)=>S[a][i]?m:m|z,0n)));
  let J=0n,Q=0n;for(let i=0;i<n;i++){let row=rows[i],m=(1n<<BigInt(n))-1n;for(let j=0;j<k;j++)m&=con[j][row[j]];check(m===bits[i],"side row separation");let [j,u,v,d]=[0,1,2,3].map(t=>row.reduce((s,a)=>s*W[a][t],1n));check((v-d)%2n===0n,"parity");J+=j;Q+=j-u+(v-d)/2n}
  check(J.toString()===r.sideCounts[k][0]&&Q.toString()===r.sideCounts[k][1],"counts");let pp=n*(n-1)/2;pairs+=pp;report[k]={rows:n,pairs:pp,J:String(J),Q:String(Q)};
  if(k===4||k===5)small[k]=rows.map(row=>row.map(x=>x.toString(36)).join("")).join("");
 }
 const M=BigInt(r.M),lo=BigInt(r.root.replace(".","")),scale=10n**21000n;check(M>=BigInt(r.baseline)&&lo**700n<M*scale&&M*scale<(lo+1n)**700n,"root");
 return {pointPairs,sidePairs:pairs,report,hist,small,root:r.root,scope:"Independently written exact point and side-code replay across all seven variable-row side books; exact bracket. Outer cardinality is checked separately; published composition lemmas."}
}
const d=process.argv[2];console.log(JSON.stringify(independent(JSON.parse(fs.readFileSync(process.argv[3],'utf8')),JSON.parse(zlib.gunzipSync(fs.readFileSync(path.join(d,'data/side_codes.json.gz')))),JSON.parse(fs.readFileSync(path.join(d,'data/bpz_seed.json'),'utf8'))),null,2));
