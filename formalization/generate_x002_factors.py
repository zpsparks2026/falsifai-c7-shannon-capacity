#!/usr/bin/env python3
"""X002 stage 1: generate actual kernel factor independence obligations.
Reuse the proven generic FactorReflection/BatchCheck lemmas from the pinned
December 7 C7 proof. No search, no native_decide, no final theorem claim.
All label and conflict masks are checked by Lean, not trusted.
"""
import hashlib, json, itertools
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "updates/2026-12-07/certificate.json"
raw = CERT.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1"
c = json.loads(raw)
seedraw = (ROOT / "upstream/data/bpz_seed.json").read_bytes()
assert hashlib.sha256(seedraw).hexdigest() == "fc10630c2b33803fbac4987fb3d195cfa0c7af308e1cc46a66a0f39e74fdc5e8"
b = json.loads(seedraw)
def digits(x):
    return tuple(x//7**j%7 for j in range(5))
def near(points):
    s=set()
    for x in points:
        ds=digits(x)
        for off in itertools.product((-1,0,1),repeat=5):
            s.add(sum(((a+t)%7)*7**j for j,(a,t) in enumerate(zip(ds,off))))
    return s
h,v=near(b["PH"]),near(b["PV"])
O=[p[0] for p in b["private_pairs"]]
N=[x for x in b["X"] if x not in h and x not in v]
D=[x for x in b["X"] if x in h]
A=[x for x in b["X"] if x in v]
Z=[x for x in N if x not in (4092,15643)]+[6494,15685]
F=[[x for x in b["I0"] if x not in set(O)],N,A,D,O,b["PH"],b["PV"],Z]+c["factors"]
assert len(F)==88 and all(len(f)==len(set(f)) and all(type(x) is int and 0<=x<16807 for x in f) for f in F)
assert sum(len(f)*(len(f)-1)//2 for f in F)==791484
ns="FalsifaiC7.X002"
out=ROOT/"formalization/FalsifaiC7/X002"
out.mkdir(parents=True,exist_ok=True)
def vec(xs): return "#v["+", ".join(map(str,xs))+"]"
def vec2(rows): return "#v["+",\n  ".join(vec(r) for r in rows)+"]"
def header(i):
    return [f"import {ns}.Factor{i}Data",f"namespace {ns}.Factor{i}",
            "open ShannonBounds.BaseC7 FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck",
            "set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000","set_option synthInstance.maxSize 8000"]
def emit(name,lines): (out/(name+".lean")).write_text("\n".join(lines)+"\n")
for i,f in enumerate(F):
    n=len(f)
    labels=[[sum(1<<t for t,x in enumerate(f) if digits(x)[j]==a) for a in range(7)] for j in range(5)]
    cols=[[sum(z for a,z in enumerate(row) if (a-k)%7 in (0,1,6)) for k in range(7)] for row in labels]
    for t,x in enumerate(f):
        mask=(1<<n)-1
        for j,a in enumerate(digits(x)): mask &= cols[j][a]
        assert mask==1<<t
    data=["import FalsifaiC7.FactorReflection",f"namespace {ns}.Factor{i}",
          "open ShannonBounds.BaseC7 FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck",
          "set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000","set_option synthInstance.maxSize 8000",
          "def pts : List ShannonBounds.BaseC7.Code := ["+", ".join(map(str,f))+"]",
          "def labels : Vector (Vector Nat 7) 5 := "+vec2(labels),
          "def columns : Vector (Vector Nat 7) 5 := "+vec2(cols),
          "theorem columnsEq : columnsFromLabels sep7 labels = columns := by decide +kernel",
          "theorem nodup : pts.Nodup := by decide +kernel",f"end {ns}.Factor{i}"]
    emit(f"Factor{i}Data",data)
    ranges=[(lo,min(32,n-lo)) for lo in range(0,n,32)]
    for k,(lo,l) in enumerate(ranges):
        body=header(i)+[
          f"private theorem check{k} : checkRange sep7 (rowsOfCodes pts) labels {lo} {l} (by decide) = true := by",
          "  unfold checkRange","  rw [columnsEq]","  apply List.all_eq_true.mpr",
          "  intro t ht","  clear ht","  fin_cases t <;>",
          "    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>",
          "    constructor <;> decide +kernel",
          f"theorem part{k} : RangeOK sep7 (rowsOfCodes pts) labels {lo} {lo+l} :=",
          f"  checkRange_sound sep7 (rowsOfCodes pts) labels {lo} {l} (by decide) check{k}",
          f"end {ns}.Factor{i}"]
        emit(f"Factor{i}Range{k}",body)
    body=[f"import {ns}.Factor{i}Range{k}" for k in range(len(ranges))]+header(i)[1:]
    prev="part0"
    for k,(lo,l) in enumerate(ranges[1:],1):
        body += [f"private theorem join{k} : RangeOK sep7 (rowsOfCodes pts) labels 0 {lo+l} :=",
                 f"  joinRanges sep7 (rowsOfCodes pts) labels {prev} part{k}"]
        prev=f"join{k}"
    body += ["theorem cover : RangeOK sep7 (rowsOfCodes pts) labels 0 pts.length := "+prev,
             "theorem independent : pairwiseOK pts = true := independentFromRange nodup labels cover",
             f"#print axioms {ns}.Factor{i}.independent",f"end {ns}.Factor{i}"]
    emit(f"Factor{i}",body)
for g in range(4):
    ids=range(g*22,(g+1)*22)
    body=[f"import {ns}.Factor{i}" for i in ids]+[f"namespace {ns}","open ShannonBounds.BaseC7",
         f"theorem group{g} : "+" ∧ ".join(f"pairwiseOK Factor{i}.pts = true" for i in ids)+" := by",
         "  exact "+("⟨"+", ".join(f"Factor{i}.independent" for i in ids)+"⟩"),
         f"#print axioms group{g}",f"end {ns}"]
    emit(f"FactorGroup{g}",body)
print("Generated 88 physical-factor modules, 4 group gates and exact label masks; no compiler success claimed.")
