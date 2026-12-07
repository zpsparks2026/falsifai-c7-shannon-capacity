#!/usr/bin/env python3
"""Independent, kernel-checkable X002 integer sums and frozen topology comparison.

No cross-separation or histogram proof is assumed in these numeric modules.
The later integration must bind the literal histograms/sizes to HistTable and
FactorTable, and bind the exact raw rows to the checked code. The old terminal
geometry is reusable ONLY if the structure, rows, masks and witnesses coincide.
"""
import hashlib, json, math
from pathlib import Path
from generate_x002_factors import ROOT,F,c,near,digits
from generate_recursive import load,reconstruct,WIDTHS
OUT=ROOT/"formalization/FalsifaiC7/X002"
NS="FalsifaiC7.X002"
OPT=["set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000",
     "set_option synthInstance.maxSize 8000","set_option exponentiation.threshold 50000"]
def module(name,imports,namespace,body):
    (OUT/(name+".lean")).write_text("\n".join(
        ["import "+m for m in imports]+["namespace "+namespace,
        "open ShannonBounds FalsifaiC7.WordCheck FalsifaiC7.Parity",
        "open scoped BigOperators"]+OPT+body+["end "+namespace])+"\n")
def vec(xs):return "#v["+", ".join(map(str,xs))+"]"
def lst(xs):return "["+", ".join(map(str,xs))+"]"
def balanced(xs):
    assert xs
    if len(xs)==1:return xs[0]
    k=len(xs)//2
    return "("+balanced(xs[:k])+" ++ "+balanced(xs[k:])+")"
def product(xs):return math.prod(xs)
def sigma(x):
    a,b,c,d,e=digits(x)
    return a+7*((9-c)%7)+49*e+343*b+2401*((9-d)%7)
E,O=near(F[1]),near(F[2]+F[3])
def hist(f):
    h=[0]*4
    for x in f:
        y=sigma(x);h[int(y in E)+2*int(y in O)]+=1
    return h
H=[hist(f) for f in F];S=[len(f) for f in F]
assert len(H)==88 and all(sum(h)==s for h,s in zip(H,S))
def mul(a,b):
    z=[0]*4
    for i in range(4):
        for j in range(4):
            e=bool((i&1 and j&1) or (i&2 and j&2))
            o=bool((i&1 and j&2) or (i&2 and j&1))
            z[int(e)+2*int(o)]+=a[i]*b[j]
    return z
def rowq(row):
    h=H[row[0]]
    for j in row[1:]:h=mul(h,H[j])
    return h[0]+h[2]
old,rules,rectangles=load()
prior=reconstruct(old,rules,rectangles)
new=reconstruct(c,rules,rectangles)
assert prior["rows"]==new["rows"]
assert prior["masks"]==new["masks"]
assert prior["reasons"]==new["reasons"]
def structure(spec):
    return [
        [{k:v for k,v in n.items() if k!="s"} for n in spec["nodes"]],
        [{k:v for k,v in r.items() if k!="s"} for r in spec["reps"]],
        [{k:v for k,v in p.items() if k!="w"} for p in spec["ports"]]]
assert structure(prior)==structure(new)
assert len(new["rows"])==22001 and len(new["ports"])==87 and len(new["reasons"])==496
assert new["mass"]==int(c["M"])
assert all(new["ports"][a]["width"]==WIDTHS[j] for row in new["rows"] for j,a in enumerate(row))
print("REUSE: all 264-node instructions, 49 representation structures, 87 token identities, 496 directed separation witnesses, 22001 rows and all row masks unchanged.")
module("SideNumericData",["FalsifaiC7.Parity","FalsifaiC7.WordCheck"],NS+".SideNumeric",[
    "def sizes : Fin 88 → Nat := !"+lst(S),
    "def histograms : Fin 88 → Counts := !["+", ".join("⟨"+", ".join(map(str,h))+"⟩" for h in H)+"]",
    "def rowProfile : (k : Nat) → (Fin (k+1) → Fin 88) → Counts",
    "  | 0,x => histograms (x 0)",
    "  | k+1,x => (rowProfile k (fun i => x (Fin.castAdd 1 i))).mul",
    "      (histograms (x (Fin.natAdd (k+1) (0 : Fin 1))))"])
module("TerminalNumericData",["FalsifaiC7.WordCheck","FalsifaiC7.Parity","FalsifaiC7.TerminalBridge"],NS+".TerminalNumeric",[
    "def tokenWidthTable : Vector Nat 87 := "+vec([p["width"] for p in new["ports"]]),
    "def tokenWeightTable : Vector Nat 87 := "+vec([p["w"] for p in new["ports"]]),
    "def tokenWidth (a : Fin 87) : Nat := tokenWidthTable[a.val]'a.isLt",
    "def tokenWeight (a : Fin 87) : Nat := tokenWeightTable[a.val]'a.isLt",
    "def alignedWeight (i : Fin 10) (a : Fin 87) : Nat :=",
    "  if tokenWidth a = FalsifaiC7.widths i then tokenWeight a else 0",
    "def weightAt (z : Nat) : Nat := ∏ i : Fin 10, alignedWeight i (decode 87 10 (by decide) z i)"])
def numeric(prefix,namespace,rows,n,data_import,summands,quarter_size=16):
    # Every list is exact ordered base-n encoding of physical rows.
    nums=[sum(a*n**j for j,a in enumerate(row)) for row in rows]
    assert len(set(nums))==len(nums)
    batches=[(lo,min(lo+32,len(nums))) for lo in range(0,len(nums),32)]
    groups=[list(range(g,min(g+8,len(batches)))) for g in range(0,len(batches),8)]
    group_names=[]
    for g,ids in enumerate(groups):
        name=f"{prefix}Group{g}";group_names.append(name)
        body=[]
        for b in ids:
            lo,hi=batches[b]
            body.append(f"def rawChunk{b} : List Nat := "+lst(nums[lo:hi]))
        body.append(f"def rawGroup{g} : List Nat := "+balanced([f"rawChunk{b}" for b in ids]))
        for label,func,values in summands:
            for b in ids:
                lo,hi=batches[b]
                body.append(f"theorem {label}Part{b} : (rawChunk{b}.map {func}).sum = {sum(values[lo:hi])} := by decide +kernel")
            total=sum(sum(values[lo:hi]) for lo,hi in (batches[b] for b in ids))
            body += [f"theorem {label}Group{g} : (rawGroup{g}.map {func}).sum = {total} := by",
                     f"  simp only [rawGroup{g}, List.map_append, List.sum_append, "+", ".join(f"{label}Part{b}" for b in ids)+"] <;> decide +kernel",
                     f"#print axioms {label}Group{g}"]
        module(name,[data_import],namespace,body)
    targets=[]
    quarter_groups=[list(range(g,min(g+quarter_size,len(groups)))) for g in range(0,len(groups),quarter_size)]
    for q,gs in enumerate(quarter_groups):
        name=f"{prefix}Shard{q}";targets.append(name)
        body=[f"def rawShard{q} : List Nat := "+balanced([f"rawGroup{g}" for g in gs])]
        for label,func,values in summands:
            total=sum(sum(values[lo:hi]) for g in gs for lo,hi in (batches[b] for b in groups[g]))
            body += [f"theorem {label}Shard{q} : (rawShard{q}.map {func}).sum = {total} := by",
                     f"  simp only [rawShard{q}, List.map_append, List.sum_append, "+", ".join(f"{label}Group{g}" for g in gs)+"] <;> decide +kernel",
                     f"#print axioms {label}Shard{q}"]
        module(name,[NS+"."+group_names[g] for g in gs],namespace,body)
    body=["def rawAll : List Nat := "+balanced([f"rawShard{q}" for q in range(len(targets))])]
    for label,func,values in summands:
        body += [f"theorem {label}Total : (rawAll.map {func}).sum = {sum(values)} := by",
                 "  simp only [rawAll, List.map_append, List.sum_append, "+", ".join(f"{label}Shard{q}" for q in range(len(targets)))+"] <;> decide +kernel",
                 f"#print axioms {label}Total"]
    module(prefix+"Total",[NS+"."+x for x in targets],namespace,body)
    print(prefix, "rows",len(rows),"shards",len(targets),"groups",len(groups),"sums",[(s[0],sum(s[2])) for s in summands])
    return targets
targets=numeric("TerminalNumeric",NS+".TerminalNumeric",new["rows"],87,NS+".TerminalNumericData",
                [("weight","weightAt",[product(new["ports"][i]["w"] for i in row) for row in new["rows"]])],quarter_size=12)
for k in range(3,10):
    rows=c["rows"][str(k)]
    assert all(len(row)==k and all(0<=a<88 for a in row) for row in rows)
    weights=[product(S[i] for i in row) for row in rows]
    qs=[rowq(row) for row in rows]
    assert (sum(weights),sum(qs))==tuple(map(int,c["sideCounts"][str(k)]))
    p=f"Side{k}Numeric";ns=NS+f".Side{k}Numeric"
    module(p+"Data",[NS+".SideNumericData"],ns,[
        "open "+NS+".SideNumeric",
        f"def weightAt (z : Nat) : Nat := ∏ i : Fin {k}, sizes (decode 88 {k} (by decide) z i)",
        f"def qAt (z : Nat) : Nat := (rowProfile {k-1} (decode 88 {k} (by decide) z)).avoid"])
    targets+=numeric(p,ns,rows,88,NS+"."+p+"Data",[("weight","weightAt",weights),("q","qAt",qs)],quarter_size=8)
report={"certificate_sha256":hashlib.sha256((ROOT/"updates/2026-12-07/certificate.json").read_bytes()).hexdigest(),
        "old_terminal_geometry_identical":True,"terminal_rows":len(new["rows"]),"terminal_mass":str(new["mass"]),
        "targets":targets,"side_counts":c["sideCounts"]}
(OUT/"independent-preflight.json").write_text(json.dumps(report,indent=2)+"\n")
print("Independent exact preflight passed. Kernel builds still required.",json.dumps(report))
