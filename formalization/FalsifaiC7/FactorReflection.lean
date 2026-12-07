/- Candidate generic reflection of checked bitset coverage to the actual upstream
   one-directional pairwiseOK and crossOK checks. No new assumptions. -/
import ShannonBounds.BaseC7Data
import FalsifaiC7.BatchCheck

namespace FalsifaiC7.FactorReflection
open ShannonBounds ShannonBounds.BaseC7
open FalsifaiC7.FastCheck FalsifaiC7.BatchCheck

set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000

def sep7 (a b : Fin 7) : Bool := !(sconf a.val b.val)

def codeDigits (x : Code) (c : Fin 5) : Fin 7 :=
  ⟨dgt (7 ^ c.val) x, dgt_lt _ x⟩

def rowsOfCodes (l : List Code) : Vector (Fin 5 → Fin 7) l.length :=
  Vector.ofFn (fun i => codeDigits (l[i.val]'i.isLt))

theorem sep7_false_of_conflict (x y : Code) (h : wconf x y = true) (c : Fin 5) :
    sep7 (codeDigits x c) (codeDigits y c) = false := by
  simp only [wconf, Bool.and_eq_true] at h
  fin_cases c <;> simp [sep7, codeDigits] <;> tauto

theorem pairwiseOK_of_mem {l : List Code} (hn : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → wconf x y = false) :
    pairwiseOK l = true := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hn
    simp only [pairwiseOK, Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro y hy
      have hne : a ≠ y := by
        intro he
        exact ha (he.symm ▸ hy)
      have hw := h a (List.mem_cons.mpr (Or.inl rfl)) y
        (List.mem_cons.mpr (Or.inr hy)) hne
      simp [hw]
    · apply ih hr
      intro x hx y hy hne
      exact h x (List.mem_cons.mpr (Or.inr hx)) y
        (List.mem_cons.mpr (Or.inr hy)) hne

theorem independentFromRange {l : List Code} (hn : l.Nodup)
    (labels : Vector (Vector Nat 7) 5)
    (h : RangeOK sep7 (rowsOfCodes l) labels 0 l.length) :
    pairwiseOK l = true := by
  apply pairwiseOK_of_mem hn
  intro x hx y hy hxy
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hy
  have hne : (⟨i, hi⟩ : Fin l.length) ≠ ⟨j, hj⟩ := by
    intro he
    have hij : i = j := congrArg Fin.val he
    exact hxy (hxi.symm.trans (by simpa only [hij] using hyj))
  obtain ⟨c, hc⟩ := coveredSeparatedAt sep7 (rowsOfCodes l) labels h
    ⟨i, hi⟩ ⟨j, hj⟩ hne
  have hsep : sep7 (codeDigits x c) (codeDigits y c) = true := by
    simpa only [rowsOfCodes, Vector.getElem_ofFn, hxi, hyj] using hc
  cases hw : wconf x y with
  | false => rfl
  | true =>
    rw [sep7_false_of_conflict x y hw c] at hsep
    contradiction

def crossMaskOK (l r : List Code) (cs : Vector (Vector Nat 7) 5) : Bool :=
  l.all (fun x => rowMask r.length cs (codeDigits x) == 0)

/-- Every target membership bit is supplied by the full target RangeOK proof.
    Thus a zero mask excludes every actual target, not just the generator hints. -/
theorem crossFromMask {l r : List Code} {labels : Vector (Vector Nat 7) 5}
    (h : RangeOK sep7 (rowsOfCodes r) labels 0 r.length)
    (hc : crossMaskOK l r (columnsFromLabels sep7 labels) = true) :
    l.all (fun x => r.all (fun y => !(wconf x y))) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  cases hw : wconf x y with
  | false => rfl
  | true =>
    obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hy
    let jf : Fin r.length := ⟨j, hj⟩
    have hjc := h jf (Nat.zero_le _) jf.isLt
    have hrow : (rowsOfCodes r)[jf.val]'jf.isLt = codeDigits y := by
      simp only [rowsOfCodes, Vector.getElem_ofFn, jf, hyj]
    have hb : (rowMask r.length (columnsFromLabels sep7 labels) (codeDigits x)).testBit j = true := by
      unfold rowMask
      apply meet_bit_true
      · simp [hj]
      · intro c _
        apply conflictBit sep7 labels c (codeDigits x c) (codeDigits y c) j
        · exact sep7_false_of_conflict x y hw c
        · have t := hjc.1 c
          -- Abstract the entire row before transporting the dependent index proof.
          exact Eq.mp (congrArg (fun row : Fin 5 → Fin 7 =>
            labels[c.val][(row c).val].testBit j = true) hrow) t
    unfold crossMaskOK at hc
    have hh := List.all_eq_true.mp hc x hx
    have hz : rowMask r.length (columnsFromLabels sep7 labels) (codeDigits x) = 0 := by
      simpa only [Nat.beq_eq_true_eq] using hh
    rw [hz] at hb
    simp at hb

#print axioms sep7_false_of_conflict
#print axioms pairwiseOK_of_mem
#print axioms independentFromRange
#print axioms crossFromMask
end FalsifaiC7.FactorReflection
