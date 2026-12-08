#!/usr/bin/env python3
"""Runner-only proof transport for unchanged legacy factor lists.

Prerequisite: generate_x002_fast_scan.py --factors (after cross/hist source
generation). Do not commit modified historical Lean files; preserve the pinned
proof in Git. The overlay replaces only split legacy Factor<i> modules'
expensive proofs with the same checked RangeOK and pairwiseOK propositions
using X002's byte-for-byte identical first 21 ordered lists and label masks.
Lean must compile the exact transport and audit transitive axioms.
"""
import hashlib,json,re,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
base=ROOT/"formalization/FalsifaiC7"
assert hashlib.sha256((ROOT/"updates/2026-12-07/certificate.json").read_bytes()).hexdigest()=="e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1"
def digits(x):return tuple(x//7**j%7 for j in range(5))
# Read the existing generated data. Importing generate_x002_factors here
# would regenerate the older expensive proof modules and undo the fast scan.
F=[]
for i in range(21):
    s=(base/"X002"/f"Factor{i}Data.lean").read_text()
    pts=re.search(r"def pts\s*:\s*List ShannonBounds\.BaseC7\.Code\s*:=\s*\[([0-9,\s]+)\]",s)
    assert pts, i
    F.append([int(x) for x in pts[1].split(",") if x.strip()])
    assert "FastShard" in (base/"X002"/f"Factor{i}.lean").read_text(), i

old=(base/"FactorData.lean").read_text()
old_lists=[[int(x) for x in s.split(",") if x.strip()] for s in
           re.findall(r"\[([0-9,\s]+)\]",old.split("def factorLists",1)[1].split("theorem factorListsNodup",1)[0])]
assert len(old_lists)==21 and old_lists==F[:21]
report=[]
for i,f in enumerate(old_lists):
    p=base/"FactorKernel"/f"Factor{i}.lean"
    d=base/"FactorKernel"/f"Factor{i}Data.lean"
    if not d.exists():continue # unchanged small legacy inline proof
    src=p.read_bytes();data=d.read_text()
    rel=p.relative_to(ROOT).as_posix()
    pinned=subprocess.check_output(["git","show","HEAD:"+rel],cwd=ROOT)
    assert src==pinned,"unreviewed legacy module change"
    # Check exact declared label/column vectors before transport; the
    # resulting Lean proof additionally checks definitional equality.
    oldlabels=data.split(f"def labels{i} :",1)[1].split(f"def columns{i} :",1)[0].split(":=",1)[1]
    oldcols=data.split(f"def columns{i} :",1)[1].split(f"theorem columnsEq{i}",1)[0].split(":=",1)[1]
    labs=[[sum(1<<t for t,x in enumerate(f) if digits(x)[j]==a) for a in range(7)] for j in range(5)]
    cols=[[sum(z for a,z in enumerate(row) if (a-k)%7 in (0,1,6)) for k in range(7)] for row in labs]
    assert list(map(int,re.findall(r"\d+",oldlabels)))==[v for row in labs for v in row]
    assert list(map(int,re.findall(r"\d+",oldcols)))==[v for row in cols for v in row]
    text=f"""import FalsifaiC7.FactorKernel.Factor{i}Data
import FalsifaiC7.X002.Factor{i}

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

theorem cover{i} : RangeOK sep7 (rowsOfCodes (factorLists {i})) labels{i} 0 (factorLists {i}).length :=
  FalsifaiC7.X002.Factor{i}.cover

theorem independent{i} : pairwiseOK (factorLists {i}) = true :=
  FalsifaiC7.X002.Factor{i}.independent

#print axioms columnsEq{i}
#print axioms cover{i}
#print axioms independent{i}
end FalsifaiC7.FactorKernel
"""
    p.write_text(text)
    report.append({"module":rel,"old_sha256":hashlib.sha256(src).hexdigest(),
                   "overlay_sha256":hashlib.sha256(p.read_bytes()).hexdigest(),
                   "factor":i,"rows":len(f),"ordered_points_identical":True,
                   "label_and_conflict_masks_identical":True})
assert len(report)>=8
out=ROOT/"formalization/FalsifaiC7/X002/legacy-factor-transport.json"
out.write_text(json.dumps(report,indent=2)+"\n")
print("Prepared",len(report),"runner-only legacy factor proof transports; kernel acceptance pending.")
