#!/usr/bin/env python3
"""X002 side-book separation, independent of physical factor proofs.

All full-book conflict masks are verified by Lean. Every row is checked
against every other row through the prior kernel-certified BatchCheck.
The separate numeric sums are bound by exact raw list equality; no digest
or generator assertion substitutes for a Lean proof.
"""
import sys,json
from generate_x002_factors import ROOT,F,c,near
OUT=ROOT/"formalization/FalsifaiC7/X002"
NS="FalsifaiC7.X002"
OPT=["set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000",
     "set_option synthInstance.maxSize 8000","set_option exponentiation.threshold 50000"]
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(7000)
def module(name,imports,namespace,body):
    (OUT/(name+".lean")).write_text("\n".join(["import "+m for m in imports]+[
        "namespace "+namespace,"open ShannonBounds FalsifaiC7.WordCheck FalsifaiC7.BatchCheck FalsifaiC7.FastCheck",
        "open scoped BigOperators"]+OPT+body+["end "+namespace])+"\n")
def vec(xs):return "#v["+", ".join(map(str,xs))+"]"
def join(items,body,prefix):
    if len(items)==1:return items[0]
    mid=len(items)//2
    lo,hi1,a=join(items[:mid],body,prefix)
    lo2,hi,b=join(items[mid:],body,prefix)
    assert hi1==lo2
    name=f"{prefix}{lo}_{hi}"
    body += [f"private theorem {name} : RangeOK SideRelation.separation rowsVector labelBits {lo} {hi} :=",
             f"  joinRanges SideRelation.separation rowsVector labelBits {a} {b}"]
    return lo,hi,name
N=[near(f) for f in F]
S=[[not any(x in N[j] for x in f) for j in range(88)] for f in F]
assert all(S[i][j]==S[j][i] for i in range(88) for j in range(88))
assert all(not S[i][i] for i in range(88)) and sum(map(sum,S))==2958
module("SideRelation",["FalsifaiC7.BatchCheck"],NS+".SideRelation",[
    "def sepMasks : Vector Nat 88 := "+vec([sum(1<<j for j,b in enumerate(row) if b) for row in S]),
    "def separation (i j : Fin 88) : Bool := (sepMasks[i.val]'i.isLt).testBit j.val",
    "theorem sepIrrefl : ∀ a : Fin 88, separation a a = false := by",
    "  intro a; fin_cases a <;> decide +kernel",
    "#print axioms sepIrrefl"])
targets=[]
for k in range(3,10):
    rows=c["rows"][str(k)];m=len(rows);n=88
    assert m==[22,59,177,530,1443,4151,14250][k-3]
    assert all(len(row)==k and all(type(a) is int and 0<=a<n for a in row) for row in rows)
    nums=[sum(a*n**j for j,a in enumerate(row)) for row in rows]
    assert len(set(nums))==m
    p=f"Side{k}Code";ns=NS+f".Side{k}Code"
    masks=[[0]*n for _ in range(k)]
    for i,row in enumerate(rows):
        for j,a in enumerate(row):masks[j][a]|=1<<i
    cols=[[0]*n for _ in range(k)]
    for j in range(k):
        for a in range(n):
            for b in range(n):
                if not S[a][b]:cols[j][a]|=masks[j][b]
    for i,row in enumerate(rows):
        bits=(1<<m)-1
        for j,a in enumerate(row):
            assert masks[j][a]&(1<<i)
            bits&=cols[j][a]
        assert bits==1<<i,(k,i)
    module(p+"Data",[NS+".SideRelation"],ns,[
        "def raw : Array Nat := #["+", ".join(map(str,nums))+"]",
        f"theorem rowCount : raw.size = {m} := by decide +kernel",
        f"def rowsVector : Vector (Fin {k} → Fin {n}) {m} :=",
        f"  Vector.ofFn (fun i => decode {n} {k} (by decide) (raw[i.val]'(by rw [rowCount]; exact i.isLt)))",
        f"def labelBits : Vector (Vector Nat {n}) {k} := "+vec([vec(col) for col in masks]),
        "#print axioms rowCount"])
    unique=list(dict.fromkeys(v for row in cols for v in row)); names={v:f"conflictMask{i}" for i,v in enumerate(unique)}
    module(p+"Hints",[NS+"."+p+"Data"],ns,[
        f"def {names[v]} : Nat := {v}" for v in unique]+[
        f"def checkedColumns : Vector (Vector Nat {n}) {k} := "+vec([vec([names[v] for v in row]) for row in cols])])
    for j in range(k):
        module(p+f"Column{j}",[NS+"."+p+"Hints"],ns,[
            f"theorem columnEq{j} : (columnsFromLabels SideRelation.separation labelBits)[{j}] = checkedColumns[{j}] := by",
            "  simp only [columnsFromLabels, Vector.getElem_ofFn] <;> decide +kernel",
            f"#print axioms columnEq{j}"])
    module(p+"Columns",[NS+"."+p+f"Column{j}" for j in range(k)],ns,[
        f"private theorem columnsEqFin (j : Fin {k}) :",
        "    (columnsFromLabels SideRelation.separation labelBits)[j.val] = checkedColumns[j.val] := by",
        "  fin_cases j"]+[f"  · exact columnEq{j}" for j in range(k)]+[
        "theorem columnsEq : columnsFromLabels SideRelation.separation labelBits = checkedColumns := by",
        "  apply Vector.ext","  intro i hi","  exact columnsEqFin ⟨i, hi⟩","#print axioms columnsEq"])
    decode=f"FalsifaiC7.WordCheck.decode {n} {k} (by decide)"
    batches=[(lo,min(32,m-lo)) for lo in range(0,m,32)]
    for b,(lo,l) in enumerate(batches):
        hi=lo+l;body=[]
        for i in range(lo,hi):
            z=nums[i]
            body += [
                f"private theorem literalCover{i} : (List.finRange {k}).all (fun c : Fin {k} => labelBits[c.val][({decode} {z} c).val].testBit {i}) = true := by decide +kernel",
                f"private theorem literalMask{i} : rowMask {m} checkedColumns ({decode} {z}) = 2 ^ {i} := by decide +kernel"]
        body += [f"theorem batchCheck{b} : checkRange SideRelation.separation rowsVector labelBits {lo} {l} (by decide) = true := by",
                 "  unfold checkRange","  rw [columnsEq]","  apply List.all_eq_true.mpr","  intro t ht","  clear ht","  fin_cases t"]
        for i in range(lo,hi):
            z=nums[i]
            body += [
                f"  · change checkAt rowsVector labelBits checkedColumns (⟨{i}, by decide⟩ : Fin {m}) = true",
                f"    have hraw : raw[{i}]'(by rw [rowCount]; decide) = {z} := by decide +kernel",
                f"    have hword : rowsVector[{i}] = {decode} {z} := by",
                "      simp only [rowsVector, Vector.getElem_ofFn] <;>",
                f"        exact congrArg ({decode}) hraw",
                f"    change ((List.finRange {k}).all (fun c : Fin {k} => labelBits[c.val][(rowsVector[{i}] c).val].testBit {i}) &&",
                f"      (rowMask {m} checkedColumns rowsVector[{i}] == 2 ^ {i})) = true",
                "    simp only [hword, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>",
                f"      exact ⟨literalCover{i}, literalMask{i}⟩"]
        body += [f"theorem batchCovered{b} : RangeOK SideRelation.separation rowsVector labelBits {lo} {hi} :=",
                 f"  checkRange_sound SideRelation.separation rowsVector labelBits {lo} {l} (by decide) batchCheck{b}",
                 f"#print axioms batchCovered{b}"]
        module(p+f"Batch{b}",[NS+"."+p+"Columns"],ns,body)
    # Each shard imports only its own bounded batches. Balanced range joins.
    group_size=16
    shard_items=[];shard_names=[]
    for g,start in enumerate(range(0,len(batches),group_size)):
        ids=list(range(start,min(start+group_size,len(batches))))
        body=[]
        lo,hi,name=join([(batches[b][0],sum(batches[b]),f"batchCovered{b}") for b in ids],body,"join")
        body += [f"theorem shardCovered{g} : RangeOK SideRelation.separation rowsVector labelBits {lo} {hi} := {name}",
                 f"#print axioms shardCovered{g}"]
        mod=p+f"Shard{g}";shard_names.append(mod);targets.append(mod);shard_items.append((lo,hi,f"shardCovered{g}"))
        module(mod,[NS+"."+p+f"Batch{b}" for b in ids],ns,body)
    body=[]
    lo,hi,name=join(shard_items,body,"joinShard")
    assert lo==0 and hi==m
    body += [f"theorem allCovered : RangeOK SideRelation.separation rowsVector labelBits 0 {m} := {name}",
             f"def code : ShannonBounds.Code (Fin 88) SideRelation.separation {k} :=",
             "  codeOfRanges SideRelation.separation SideRelation.sepIrrefl rowsVector labelBits allCovered",
             "#print axioms code",
             "private theorem decodedList {α : Type*} {m : Nat} (a : Array Nat)",
             "    (ha : a.size = m) (f : Nat → α) :",
             "    (Vector.ofFn (fun i : Fin m => f (a[i.val]'(by rw [ha]; exact i.isLt)))).toList = a.toList.map f := by",
             "  apply List.ext_getElem","  · simp [ha]","  · intro i hi hj",
             "    simp only [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map, Array.getElem_toList]",
             f"private theorem rowsToRawList : rowsVector.toList = raw.toList.map ({decode}) :=",
             f"  decodedList raw rowCount ({decode})",
             f"theorem sumRaw (f : (Fin {k} → Fin 88) → Nat) :",
             f"    (∑ x ∈ code.C, f x) = (raw.toList.map (fun z => f ({decode} z))).sum := by",
             "  change (Multiset.map f (rowsVector.toList : Multiset (Fin "+str(k)+" → Fin 88))).sum = _",
             "  rw [Multiset.map_coe, Multiset.sum_coe]",
             "  simp only [rowsToRawList, List.map_map, Function.comp_def]",
             "#print axioms sumRaw"]
    module(p+"All",[NS+"."+s for s in shard_names],ns,body)
    print(f"Side{k}: {m} rows, {m*(m-1)//2} pairs, {len(shard_names)} proof shards; preflight only.")
(OUT/"side-code-targets.json").write_text(json.dumps(targets,indent=2)+"\n")
print("All side-code preflights passed; kernel compilation pending:",targets)
