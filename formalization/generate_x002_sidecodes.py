#!/usr/bin/env python3
"""Frozen X002 side-book separation: bounded kernel-only RangeOK batches.
The numeric proofs are separate, and their raw lists must match these exact words.
No search or trusted mask hints; the kernel checks each column and each row.
"""
import sys
from generate_x002_factors import ROOT,F,c,near
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(7000)
OUT=ROOT/"formalization/FalsifaiC7/X002"
NS="FalsifaiC7.X002"
OPT=["set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000",
     "set_option synthInstance.maxSize 8000","set_option exponentiation.threshold 50000"]
def vec(xs):return "#v["+", ".join(map(str,xs))+"]"
def module(name,imports,ns,body):
    (OUT/(name+".lean")).write_text("\n".join(["import "+s for s in imports]+[
        "namespace "+ns,"open ShannonBounds FalsifaiC7.WordCheck FalsifaiC7.BatchCheck",
        "open scoped BigOperators"]+OPT+body+["end "+ns])+"\n")
N=[near(f) for f in F]
S=[[not any(x in N[j] for x in f) for j in range(88)] for f in F]
assert sum(sum(row) for row in S)==2958
assert all(not S[i][i] and S[i][j]==S[j][i] for i in range(88) for j in range(88))
for k in range(3,10):
    prefix=f"Side{k}Code";ns=NS+"."+prefix
    rows=c["rows"][str(k)];m=len(rows);n=88
    assert m==[22,59,177,530,1443,4151,14250][k-3]
    assert all(len(row)==k and all(type(a) is int and 0<=a<n for a in row) for row in rows)
    nums=[sum(a*n**j for j,a in enumerate(row)) for row in rows]
    assert len(set(nums))==m
    labels=[[0]*n for _ in range(k)]
    for i,row in enumerate(rows):
        for j,a in enumerate(row):labels[j][a]|=1<<i
    cols=[[0]*n for _ in range(k)]
    for j in range(k):
        for a in range(n):
            for z in range(n):
                if not S[a][z]:cols[j][a]|=labels[j][z]
    for i,row in enumerate(rows):
        bits=(1<<m)-1
        for j,a in enumerate(row):
            assert labels[j][a] & (1<<i)
            bits &= cols[j][a]
        assert bits==1<<i,(k,i)
    decode=f"FalsifaiC7.WordCheck.decode 88 {k} (by decide)"
    def emit(suffix,imports,body):module(prefix+suffix,imports,ns,body)
    emit("Data",[NS+".FactorTable","FalsifaiC7.BatchCheck","FalsifaiC7.WordCheck"],[
        "def raw : Array Nat := #["+", ".join(map(str,nums))+"]",
        f"theorem rowCount : raw.size = {m} := by decide +kernel",
        f"def rowsVector : Vector (Fin {k} → Fin 88) {m} :=",
        f"  Vector.ofFn (fun i => {decode} (raw[i.val]'(by rw [rowCount]; exact i.isLt)))",
        f"def labelBits : Vector (Vector Nat 88) {k} := "+vec([vec(c) for c in labels])])
    unique=list(dict.fromkeys(x for col in cols for x in col))
    names={x:f"cm{i}" for i,x in enumerate(unique)}
    emit("Hints",[NS+"."+prefix+"Data"],[f"def {names[x]} : Nat := {x}" for x in unique]+[
        f"def checkedColumns : Vector (Vector Nat 88) {k} := "+vec([vec([names[x] for x in col]) for col in cols])])
    for j in range(k):
        emit(f"Column{j}",[NS+"."+prefix+"Hints"],[
            f"theorem columnEq{j} : (columnsFromLabels {NS}.separation labelBits)[{j}] = checkedColumns[{j}] := by",
            "  simp only [columnsFromLabels, Vector.getElem_ofFn] <;> decide +kernel",
            f"#print axioms columnEq{j}"])
    emit("Columns",[NS+"."+prefix+f"Column{j}" for j in range(k)],[
        f"private theorem columnsEqFin (j : Fin {k}) :",
        f"    (columnsFromLabels {NS}.separation labelBits)[j.val] = checkedColumns[j.val] := by",
        "  fin_cases j"]+[f"  · exact columnEq{j}" for j in range(k)]+[
        f"theorem columnsEq : columnsFromLabels {NS}.separation labelBits = checkedColumns := by",
        "  apply Vector.ext","  intro i hi","  exact columnsEqFin ⟨i,hi⟩",
        "#print axioms columnsEq"])
    batches=[(lo,min(32,m-lo)) for lo in range(0,m,32)]
    sep=NS+".separation"
    for b,(lo,length) in enumerate(batches):
        hi=lo+length
        body=[]
        for idx in range(lo,hi):
            z=nums[idx]
            body += [
                f"private theorem literalCover{idx} : (List.finRange {k}).all (fun c : Fin {k} => labelBits[c.val][({decode} {z} c).val].testBit {idx}) = true := by decide +kernel",
                f"private theorem literalMask{idx} : FalsifaiC7.FastCheck.rowMask {m} checkedColumns ({decode} {z}) = 2 ^ {idx} := by decide +kernel"]
        body += [f"theorem batchCheck{b} : checkRange {sep} rowsVector labelBits {lo} {length} (by decide) = true := by",
                 "  unfold checkRange","  rw [columnsEq]","  apply List.all_eq_true.mpr",
                 "  intro t ht","  clear ht","  fin_cases t"]
        for idx in range(lo,hi):
            z=nums[idx]
            body += [
                f"  · change checkAt rowsVector labelBits checkedColumns (⟨{idx}, by decide⟩ : Fin {m}) = true",
                f"    have hraw : raw[{idx}]'(by rw [rowCount]; decide) = {z} := by decide +kernel",
                f"    have hword : rowsVector[{idx}] = {decode} {z} := by",
                "      simp only [rowsVector, Vector.getElem_ofFn] <;>",
                f"        exact congrArg ({decode}) hraw",
                f"    change ((List.finRange {k}).all (fun c : Fin {k} => labelBits[c.val][(rowsVector[{idx}] c).val].testBit {idx}) &&",
                f"      (FalsifaiC7.FastCheck.rowMask {m} checkedColumns rowsVector[{idx}] == 2 ^ {idx})) = true",
                "    simp only [hword, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>",
                f"      exact ⟨literalCover{idx}, literalMask{idx}⟩"]
        body += [f"theorem batchCovered{b} : RangeOK {sep} rowsVector labelBits {lo} {hi} :=",
                 f"  checkRange_sound {sep} rowsVector labelBits {lo} {length} (by decide) batchCheck{b}",
                 f"#print axioms batchCovered{b}"]
        emit(f"Batch{b}",[NS+"."+prefix+"Columns"],body)
    # Bounded group checkpoints. Complete contiguous range proofs compose
    # without omitting cross-group pairs because every bitset covers ALL rows.
    groups=[list(range(g,min(g+16,len(batches)))) for g in range(0,len(batches),16)]
    for g,ids in enumerate(groups):
        lo=batches[ids[0]][0];hi=sum(batches[ids[-1]])
        body=[];prev=f"batchCovered{ids[0]}"
        for b in ids[1:]:
            end=sum(batches[b]);name=f"join{g}_{b}"
            body += [f"private theorem {name} : RangeOK {sep} rowsVector labelBits {lo} {end} :=",
                     f"  joinRanges {sep} rowsVector labelBits {prev} batchCovered{b}"]
            prev=name
        body += [f"theorem groupCovered{g} : RangeOK {sep} rowsVector labelBits {lo} {hi} := {prev}",
                 f"#print axioms groupCovered{g}"]
        emit(f"Group{g}",[NS+"."+prefix+f"Batch{b}" for b in ids],body)
    body=[];prev="groupCovered0"
    for g,ids in enumerate(groups[1:],1):
        end=sum(batches[ids[-1]]);name=f"covered{g}"
        body += [f"private theorem {name} : RangeOK {sep} rowsVector labelBits 0 {end} :=",
                 f"  joinRanges {sep} rowsVector labelBits {prev} groupCovered{g}"]
        prev=name
    body += [f"theorem allCovered : RangeOK {sep} rowsVector labelBits 0 {m} := {prev}",
             f"def code : ShannonBounds.Code (Fin 88) {sep} {k} := codeOfRanges {sep} {NS}.sepIrrefl rowsVector labelBits allCovered",
             "#print axioms allCovered","#print axioms code"]
    emit("Complete",[NS+"."+prefix+f"Group{g}" for g in range(len(groups))],body)
    print(f"Side{k}: {m} rows, {len(batches)} batches, {len(groups)} groups, {len(unique)} shared columns; {m*(m-1)//2} exact unordered row pairs checked externally. Lean pending.")
