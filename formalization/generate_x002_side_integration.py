#!/usr/bin/env python3
"""Bind every audited arithmetic shard to actual checked side-code geometry.
No recomputed numerical assumptions: Lean checks exact ordered list identity,
size and histogram table transport, and physical disjoint-union cardinality.
"""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
raw=(ROOT/"updates/2026-12-07/certificate.json").read_bytes()
assert hashlib.sha256(raw).hexdigest()=="e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1"
c=json.loads(raw)
OUT=ROOT/"formalization/FalsifaiC7/X002"
NS="FalsifaiC7.X002"
def module(name,imports,ns,body,physical=False):
    (OUT/(name+".lean")).write_text("\n".join(["import "+s for s in imports]+[
        "namespace "+ns,
        "open ShannonBounds SimpleGraph" + (" ShannonBounds.BaseC7" if physical else ""),
        "open FalsifaiC7.WordCheck FalsifaiC7.BatchCheck FalsifaiC7.Parity",
        "open scoped BigOperators","set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 64000000","set_option synthInstance.maxSize 8000",
        "set_option exponentiation.threshold 50000"]+body+["end "+ns])+"\n")
for k in range(3,10):
    p=f"Side{k}Code";ns=NS+"."+p;num=NS+f".Side{k}Numeric";m=len(c["rows"][str(k)])
    j,q=map(int,c["sideCounts"][str(k)])
    d=f"decode 88 {k} (by decide)"
    body=[
        f"theorem rawMatch : raw.toList = {num}.rawAll := by",
        "  rfl",
        "private theorem decodedList {α : Type*} {m : Nat} (a : Array Nat)",
        "    (ha : a.size = m) (f : Nat → α) :",
        "    (Vector.ofFn (fun i : Fin m => f (a[i.val]'(by rw [ha]; exact i.isLt)))).toList =",
        "      a.toList.map f := by",
        "  apply List.ext_getElem",
        "  · simp [ha]",
        "  · intro i hi hj",
        "    simp only [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map, Array.getElem_toList]",
        f"private theorem rowsToRawList : rowsVector.toList = raw.toList.map ({d}) :=",
        f"  decodedList raw rowCount ({d})",
        "private theorem sumCodeRows {n k m : Nat} (sep : Fin n → Fin n → Bool)",
        "    (hirr : ∀ a, sep a a = false) (rows : Vector (Fin k → Fin n) m)",
        "    (labels : Vector (Vector Nat n) k) (h : RangeOK sep rows labels 0 m)",
        "    (f : (Fin k → Fin n) → Nat) :",
        "    (∑ x ∈ (codeOfRanges sep hirr rows labels h).C, f x) = (rows.toList.map f).sum := by",
        "  change (Multiset.map f (rows.toList : Multiset (Fin k → Fin n))).sum = _",
        "  rw [Multiset.map_coe, Multiset.sum_coe]",
        f"theorem codeSumRaw (f : (Fin {k} → Fin 88) → Nat) :",
        f"    (∑ x ∈ code.C, f x) = (raw.toList.map (fun z => f ({d} z))).sum := by",
        "  calc",
        "    (∑ x ∈ code.C, f x) = (rowsVector.toList.map f).sum :=",
        f"      sumCodeRows {NS}.SideRelation.separation {NS}.SideRelation.sepIrrefl rowsVector labelBits allCovered f",
        "    _ = _ := by simp only [rowsToRawList, List.map_map, Function.comp_def]",
        f"theorem weightSum : (∑ x ∈ code.C, ∏ i, {NS}.SideNumeric.sizes (x i)) = {j} := by",
        f"  rw [codeSumRaw (fun x => ∏ i, {NS}.SideNumeric.sizes (x i))]",
        f"  change (raw.toList.map {num}.weightAt).sum = {j}",
        f"  rw [rawMatch, {num}.weightTotal]",
        f"theorem qSum : (∑ x ∈ code.C, ({NS}.SideNumeric.rowProfile {k-1} x).avoid) = {q} := by",
        f"  rw [codeSumRaw (fun x => ({NS}.SideNumeric.rowProfile {k-1} x).avoid)]",
        f"  change (raw.toList.map {num}.qAt).sum = {q}",
        f"  rw [rawMatch, {num}.qTotal]",
        "#print axioms rawMatch","#print axioms codeSumRaw","#print axioms weightSum","#print axioms qSum"]
    module(f"Side{k}Bound", [NS+"."+p+"Complete",num+"Total"],ns,body)
    body=[
        f"theorem relationMatch : {NS}.SideRelation.separation = {NS}.separation := by rfl",
        f"def relationCode : ShannonBounds.Code (Fin 88) {NS}.separation {k} := code",
        f"theorem transformedPhysicalSize : (codeSet {NS}.Physical.transformedRealisation code).card = {j} := by",
        "  rw [card_codeSet]",
        f"  simpa only [Realisation.w, {NS}.Physical.transformedRealisation, {NS}.Physical.transformedSize] using weightSum",
        "theorem transformedPhysicalIndependence :",
        f"    (strongPower G5 {k}).IsIndepSet ↑(codeSet {NS}.Physical.transformedRealisation code) :=",
        f"  isIndepSet_codeSet {NS}.Physical.transformedRealisation code",
        "theorem physicalQ :",
        f"    (far (strongPower G5 {k}) (codeSet {NS}.Physical.transformedRealisation code)",
        f"      (FalsifaiC7.PhysicalParity.paritySet FalsifaiC7.FactorMasks.evenBase FalsifaiC7.FactorMasks.oddBase {k} false)).card = {q} := by",
        f"  rw [{NS}.Physical.codeFarCard {k-1} code]",
        "  exact qSum",
        "#print axioms relationMatch","#print axioms transformedPhysicalSize",
        "#print axioms transformedPhysicalIndependence","#print axioms physicalQ"]
    module(f"Side{k}Physical",[NS+f".Side{k}Bound",NS+".Physical"],ns,body,physical=True)
(OUT/"AllSides.lean").write_text("\n".join(f"import {NS}.Side{k}Physical" for k in range(3,10))+"\n")
print("Generated independent exact numeric-to-code bindings and all seven physical J/Q binding obligations. No compiler success claimed.")
