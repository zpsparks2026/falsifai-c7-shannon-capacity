#!/usr/bin/env python3
"""X002 stage 2: exact physical cross separation, reusing stage-one proofs.
All claimed positive edges have explicit kernel witnesses. No native evaluation.
"""
from generate_x002_factors import ROOT, F, c, ns, out, digits, near, emit, vec, vec2
import functools
from collections import defaultdict
opt=["set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000","set_option synthInstance.maxSize 8000"]
opens=["open ShannonBounds SimpleGraph ShannonBounds.BaseC7",
       "open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck"]
def module(name, imports, body):
    emit(name,[f"import {x}" for x in imports]+[f"namespace {ns}"]+opens+opt+body+[f"end {ns}"])
def typed(xs): return "(["+", ".join(map(str,xs))+"] : List BaseC7.Code)"
def chunks(xs): return [xs[k:k+32] for k in range(0,len(xs),32)]
N=[near(f) for f in F]
S=[[not any(x in N[j] for x in f) for j in range(88)] for f in F]
assert all(not S[i][i] and S[i][j]==S[j][i] for i in range(88) for j in range(88))
edges=[(i,j) for i in range(88) for j in range(i+1,88) if S[i][j]]
assert len(edges)==1479
data=[f"{ns}.Factor{i}Data" for i in range(88)]
module("FactorTable",data,[
    "def factorLists : Fin 88 → List BaseC7.Code := !["+", ".join(f"Factor{i}.pts" for i in range(88))+"]",
    "def factorSet (i : Fin 88) : Finset BaseC7.Code := (factorLists i).toFinset",
    "def expectedSizes : Fin 88 → Nat := !["+", ".join(str(len(f)) for f in F)+"]",
    "def sepMasks : Vector Nat 88 := "+vec([sum(1<<j for j,v in enumerate(row) if v) for row in S]),
    "def separation (i j : Fin 88) : Bool := (sepMasks[i.val]'i.isLt).testBit j.val",
    "theorem sepIrrefl : ∀ a : Fin 88, separation a a = false := by",
    "  intro a; fin_cases a <;> decide +kernel",
    "theorem factorListsNodup (i : Fin 88) : (factorLists i).Nodup := by",
    "  fin_cases i"]+[f"  · exact Factor{i}.nodup" for i in range(88)]+[
    "theorem allSizes (i : Fin 88) : (factorSet i).card = expectedSizes i := by",
    "  rw [factorSet, List.toFinset_card_of_nodup (factorListsNodup i)]",
    "  fin_cases i <;> rfl",
    "#print axioms allSizes","#print axioms sepIrrefl"])
module("CrossBridge",[],[]) if False else None
module("CrossBridge",[f"{ns}.FactorTable"],[
    "theorem appendAllTrue {a b : List BaseC7.Code} {p : BaseC7.Code → Bool}",
    "    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by",
    "  apply List.all_eq_true.mpr","  intro x hx",
    "  rcases List.mem_append.mp hx with hx | hx",
    "  · exact List.all_eq_true.mp ha x hx","  · exact List.all_eq_true.mp hb x hx",
    "theorem sepOfCheck (xs ys : List BaseC7.Code)",
    "    (h : xs.all (fun x => ys.all (fun y => !(wconf x y))) = true) :",
    "    Sep G5 xs.toFinset ys.toFinset := by",
    "  intro x hx y hy hc",
    "  have h1 := List.all_eq_true.mp h x (List.mem_toFinset.mp hx)",
    "  have h2 := List.all_eq_true.mp h1 y (List.mem_toFinset.mp hy)",
    "  have hw : wconf x y = false := by simpa using h2",
    "  exact Bool.false_ne_true (hw.symm.trans ((conflict_G5 x y).mp hc))",
    "theorem sepReverse {P Q : Finset BaseC7.Code} (h : Sep G5 P Q) : Sep G5 Q P :=",
    "  fun x hx y hy hc => h y hy x hx (conflict_symm hc)",
    "#print axioms sepOfCheck","#print axioms sepReverse"])
by_source=defaultdict(list)
for i,j in edges:
    if len(F[i])>len(F[j]): i,j=j,i
    by_source[i].append(j)
# Each positive undirected edge is checked once, from its smaller list;
# symmetry in the actual graph supplies the reverse direction.
for i,targets in sorted(by_source.items()):
    name=f"CrossSource{i}"
    parts=chunks(F[i])
    body=[f"private theorem sourceChunks{i} : Factor{i}.pts =",
          "  "+" ++\n  ".join(typed(p) for p in parts)+" := by rfl"]
    for j in targets:
        pred=f"(fun x => rowMask Factor{j}.pts.length Factor{j}.columns (codeDigits x) == 0)"
        body += [f"private theorem maskCheck{i}_{j} : crossMaskOK Factor{i}.pts Factor{j}.pts Factor{j}.columns = true := by",
                 "  unfold crossMaskOK",f"  rw [sourceChunks{i}]"]
        for z,p in enumerate(parts):
            body += [f"  have h{z} : {typed(p)}.all {pred} = true := by decide +kernel"]
        term=f"h{len(parts)-1}"
        for z in reversed(range(len(parts)-1)):
            term=f"(appendAllTrue h{z} {term})"
        body += ["  exact "+term,
                 f"theorem edge{i}_{j} : Sep G5 (factorSet {i}) (factorSet {j}) := by",
                 f"  change Sep G5 Factor{i}.pts.toFinset Factor{j}.pts.toFinset",
                 f"  exact sepOfCheck _ _ (crossFromMask Factor{j}.cover (by rw [Factor{j}.columnsEq]; exact maskCheck{i}_{j}))"]
    module(name,[f"{ns}.CrossBridge"]+[f"{ns}.Factor{j}" for j in targets],body)
# Recombine all directed edges into the exact Fin 88 interface.
for i in range(88):
    deps=set()
    body=[f"theorem crossRow{i} (j : Fin 88) : separation {i} j = true → Sep G5 (factorSet {i}) (factorSet j) := by",
          "  fin_cases j"]
    for j in range(88):
        if S[i][j]:
            a,b=(i,j) if len(F[i])<len(F[j]) or (len(F[i])==len(F[j]) and i<j) else (j,i)
            deps.add(a)
            body += [f"  · exact fun _ => "+(f"edge{a}_{b}" if a==i else f"sepReverse edge{a}_{b}")]
        else:
            body += ["  · intro h",f"    have hf : separation {i} {j} = false := by decide +kernel",
                     "    exact False.elim (Bool.false_ne_true (hf.symm.trans h))"]
    body += [f"#print axioms crossRow{i}"]
    module(f"CrossRow{i}",[f"{ns}.CrossBridge"]+[f"{ns}.CrossSource{a}" for a in sorted(deps)],body)
for g in range(8):
    ids=list(range(g*11,(g+1)*11))
    # Expose one audited group theorem, not just successful module imports.
    body=[f"theorem crossGroup{g} : "+" ∧ ".join(f"(∀ j : Fin 88, separation {i} j = true → Sep G5 (factorSet {i}) (factorSet j))" for i in ids)+" := by",
          "  exact ⟨"+", ".join(f"crossRow{i}" for i in ids)+"⟩",f"#print axioms crossGroup{g}"]
    module(f"CrossGroup{g}",[f"{ns}.CrossRow{i}" for i in ids],body)
body=["theorem crossSound (i j : Fin 88) (h : separation i j = true) : Sep G5 (factorSet i) (factorSet j) := by",
      "  fin_cases i"]+[f"  · exact crossRow{i} j h" for i in range(88)]
body += ["theorem allIndependentChecks (i : Fin 88) : pairwiseOK (factorLists i) = true := by",
         "  fin_cases i"]+[f"  · exact Factor{i}.independent" for i in range(88)]
body += ["theorem factorIndependent (i : Fin 88) : G5.IsIndepSet ↑(factorSet i) := by",
         "  intro x hx y hy hne hadj",
         "  have hx' : x ∈ factorLists i := by simpa [factorSet] using hx",
         "  have hy' : y ∈ factorLists i := by simpa [factorSet] using hy",
         "  have hc := pairwiseOK_forall (allIndependentChecks i) x hx' y hy' hne",
         "  exact Bool.false_ne_true (hc.symm.trans hadj.2)",
         "def realisation : Realisation (Fin 88) separation G5 where",
         "  P := factorSet","  hindep := factorIndependent","  hsep := crossSound",
         "#print axioms realisation"]
module("Realisation",[f"{ns}.CrossGroup{g}" for g in range(8)]+[f"{ns}.FactorGroup{g}" for g in range(4)],body)
print("Generated all",len(edges),"undirected cross-separation witnesses;",sum(min(len(F[i]),len(F[j])) for i,j in edges),"small-side point checks. Lean compilation pending.")
