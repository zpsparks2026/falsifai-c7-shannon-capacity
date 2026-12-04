/- Copyright (c) 2026 Zach Sparks (falsIF.ai). MIT.
   Bounded, proof-carrying side-code checks with independently checked label masks.
   Candidate masks are untrusted hints: every row's actual label must be included.
   No false negative conflict bits are possible once every range is proved.
   Concrete checks use native_decide; compilation of this module is required. -/
import FalsifaiC7.FastCheck
import Mathlib.Tactic

namespace FalsifaiC7.BatchCheck
open ShannonBounds FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

/-- Little-endian chunks of 512 bits. The checker does not assume these
    chunks are correctly generated: it checks the resulting actual bits. -/
def packBits : List Nat → Nat
  | [] => 0
  | b :: bs => b ||| (packBits bs <<< 512)

def orBits {T : Type*} (f : T → Nat) : List T → Nat
  | [] => 0
  | x :: xs => f x ||| orBits f xs

theorem orBits_contains {T : Type*} (f : T → Nat) (xs : List T)
    (x : T) (j : Nat) (hx : x ∈ xs) (hbit : (f x).testBit j = true) :
    (orBits f xs).testBit j = true := by
  induction xs with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with he | hr
    · have hb : (f a).testBit j = true := by simpa only [← he] using hbit
      simp [orBits, hb]
    · have hb := ih hr
      simp [orBits, hb]

/-- OR together the supplied label masks for all labels that do not separate. -/
def columnsFromLabels {n k : Nat} (sep : Fin n → Fin n → Bool)
    (labels : Vector (Vector Nat n) k) : Vector (Vector Nat n) k :=
  Vector.ofFn (fun c => Vector.ofFn (fun a =>
    orBits (fun b : Fin n => if sep a b then 0 else labels[c.val][b.val])
      (List.finRange n)))

/-- A nonseparating label whose membership bit was checked is necessarily
    included in the conflict mask. This is the no-false-negative direction. -/
theorem conflictBit {n k : Nat} (sep : Fin n → Fin n → Bool)
    (labels : Vector (Vector Nat n) k) (c : Fin k) (a b : Fin n)
    (j : Nat) (hs : sep a b = false)
    (hb : labels[c.val][b.val].testBit j = true) :
    (columnsFromLabels sep labels)[c.val][a.val].testBit j = true := by
  simp only [columnsFromLabels, Vector.getElem_ofFn]
  apply orBits_contains _ _ b j (List.mem_finRange b)
  simp [hs, hb]

def indexAt {m len : Nat} (lo : Nat) (h : lo + len ≤ m)
    (t : Fin len) : Fin m := ⟨lo + t.val, by omega⟩

def coverCheck {n k m : Nat} (rows : Vector (Fin k → Fin n) m)
    (labels : Vector (Vector Nat n) k) (i : Fin m) : Bool :=
  (List.finRange k).all (fun c => labels[c.val][(rows[i.val] c).val].testBit i.val)

/-- Each checked index satisfies both its label inclusion and full-book
    conflict test. Every batch compares against ALL rows, not just its own. -/
def RangeOK {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m) (labels : Vector (Vector Nat n) k)
    (lo hi : Nat) : Prop :=
  ∀ i : Fin m, lo ≤ i.val → i.val < hi →
    (∀ c : Fin k, labels[c.val][(rows[i.val] c).val].testBit i.val = true) ∧
    rowMask m (columnsFromLabels sep labels) rows[i.val] = 2 ^ i.val

/-- Put the dependent vector lookup inside a function on Fin m.
    Equality transport then uses congrArg on a well-typed function,
    rather than rewriting a dependent getElem proof in place. -/
def checkAt {n k m : Nat} (rows : Vector (Fin k → Fin n) m)
    (labels cs : Vector (Vector Nat n) k) (i : Fin m) : Bool :=
  coverCheck rows labels i && (rowMask m cs rows[i.val] == 2 ^ i.val)

def checkRange {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m) (labels : Vector (Vector Nat n) k)
    (lo len : Nat) (h : lo + len ≤ m) : Bool :=
  let cs := columnsFromLabels sep labels
  (List.finRange len).all (fun t => checkAt rows labels cs (indexAt lo h t))

theorem checkRange_sound {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m) (labels : Vector (Vector Nat n) k)
    (lo len : Nat) (hbound : lo + len ≤ m)
    (h : checkRange sep rows labels lo len hbound = true) :
    RangeOK sep rows labels lo (lo + len) := by
  intro i hlo hhi
  let t : Fin len := ⟨i.val - lo, by omega⟩
  have he : indexAt lo hbound t = i := by
    apply Fin.ext
    change lo + (i.val - lo) = i.val
    omega
  unfold checkRange at h
  have hh := List.all_eq_true.mp h t (List.mem_finRange t)
  change checkAt rows labels (columnsFromLabels sep labels) (indexAt lo hbound t) = true at hh
  have ht : checkAt rows labels (columnsFromLabels sep labels) i = true :=
    (congrArg (checkAt rows labels (columnsFromLabels sep labels)) he).symm.trans hh
  unfold checkAt at ht
  simp only [Bool.and_eq_true, Nat.beq_eq_true_eq] at ht
  refine ⟨?_, ht.2⟩
  intro c
  exact List.all_eq_true.mp ht.1 c (List.mem_finRange c)

/-- Adjacent half-open intervals compose, without an unchecked gap. -/
theorem joinRanges {n k m lo mid hi : Nat} (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m) (labels : Vector (Vector Nat n) k)
    (h₁ : RangeOK sep rows labels lo mid)
    (h₂ : RangeOK sep rows labels mid hi) :
    RangeOK sep rows labels lo hi := by
  intro i hlo hhi
  by_cases hmid : i.val < mid
  · exact h₁ i hlo hmid
  · exact h₂ i (by omega) hhi

/-- Complete coverage forces a separating coordinate for every distinct
    pair of row indices, even when the two indices lie in different batches. -/
theorem coveredSeparatedAt {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m) (labels : Vector (Vector Nat n) k)
    (h : RangeOK sep rows labels 0 m) (i j : Fin m) (hne : i ≠ j) :
    ∃ c : Fin k, sep (rows[i.val] c) (rows[j.val] c) = true := by
  classical
  by_contra hbad
  have hno : ∀ c : Fin k, sep (rows[i.val] c) (rows[j.val] c) = false := by
    intro c
    cases he : sep (rows[i.val] c) (rows[j.val] c) with
    | false => rfl
    | true => exact (hbad ⟨c, he⟩).elim
  have hi := h i (Nat.zero_le _) i.isLt
  have hj := h j (Nat.zero_le _) j.isLt
  have hb : (rowMask m (columnsFromLabels sep labels) rows[i.val]).testBit j.val = true := by
    unfold rowMask
    apply meet_bit_true
    · simp [j.isLt]
    · intro c _
      exact conflictBit sep labels c (rows[i.val] c) (rows[j.val] c) j.val
        (hno c) (hj.1 c)
  rw [hi.2, Nat.testBit_two_pow] at hb
  exact hne (Fin.ext (of_decide_eq_true hb))

theorem coveredNodup {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (hirr : ∀ a, sep a a = false) (rows : Vector (Fin k → Fin n) m)
    (labels : Vector (Vector Nat n) k)
    (h : RangeOK sep rows labels 0 m) : rows.toList.Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro i j he
  by_contra hneq
  have hi : i.val < m := by simpa using i.isLt
  have hj : j.val < m := by simpa using j.isLt
  have hne : (⟨i.val, hi⟩ : Fin m) ≠ ⟨j.val, hj⟩ := by
    intro eq
    apply hneq
    apply Fin.ext
    exact congrArg (fun t : Fin m => t.val) eq
  obtain ⟨c, hc⟩ := coveredSeparatedAt sep rows labels h ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
  have he' : rows[i.val]'hi = rows[j.val]'hj := by simpa using he
  change sep ((rows[i.val]'hi) c) ((rows[j.val]'hj) c) = true at hc
  rw [he', hirr] at hc
  contradiction

/-- Soundness: build exactly the BPZ Code from the checked row vector,
    from complete adjacent range proofs, including all cross-batch pairs. -/
def codeOfRanges {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (hirr : ∀ a, sep a a = false) (rows : Vector (Fin k → Fin n) m)
    (labels : Vector (Vector Nat n) k)
    (h : RangeOK sep rows labels 0 m) : ShannonBounds.Code (Fin n) sep k where
  C := ⟨(rows.toList : Multiset (Fin k → Fin n)), by
    simpa using coveredNodup sep hirr rows labels h⟩
  hsep := by
    intro x hx y hy hxy
    rw [Finset.mem_mk, Multiset.mem_coe] at hx hy
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, hf⟩ := List.mem_iff_getElem.mp hy
    have hi' : i < m := by simpa using hi
    have hj' : j < m := by simpa using hj
    have he' : rows[i]'hi' = x := by simpa using he
    have hf' : rows[j]'hj' = y := by simpa using hf
    have hn : (⟨i, hi'⟩ : Fin m) ≠ ⟨j, hj'⟩ := by
      intro eq
      have hij : i = j := congrArg Fin.val eq
      exact hxy (he'.symm.trans (by simpa only [hij] using hf'))
    obtain ⟨c, hc⟩ := coveredSeparatedAt sep rows labels h ⟨i, hi'⟩ ⟨j, hj'⟩ hn
    change sep ((rows[i]'hi') c) ((rows[j]'hj') c) = true at hc
    rw [he', hf'] at hc
    exact ⟨c, hc⟩

/- The same checker must accept a valid code and reject an omitted label bit,
   duplicates, and a relation with no separating labels. -/
def smokeMasks : Vector (Vector Nat 3) 1 := #v[#v[1,2,4]]
def missingMasks : Vector (Vector Nat 3) 1 := #v[#v[0,2,4]]
def duplicateMasks : Vector (Vector Nat 3) 1 := #v[#v[7,0,0]]

example : checkRange smokeSep smokeRows smokeMasks 0 1 (by decide) = true := by decide
example : checkRange smokeSep smokeRows smokeMasks 1 2 (by decide) = true := by decide
example : checkRange smokeSep smokeRows missingMasks 0 1 (by decide) = false := by decide
example : checkRange smokeSep duplicateRows duplicateMasks 0 3 (by decide) = false := by decide
example : checkRange (fun _ _ => false) smokeRows smokeMasks 0 3 (by decide) = false := by decide

example : RangeOK smokeSep smokeRows smokeMasks 0 3 := by
  exact joinRanges smokeSep smokeRows smokeMasks
    (checkRange_sound smokeSep smokeRows smokeMasks 0 1 (by decide) (by decide))
    (checkRange_sound smokeSep smokeRows smokeMasks 1 2 (by decide) (by decide))

#print axioms orBits_contains
#print axioms conflictBit
#print axioms checkRange_sound
#print axioms joinRanges
#print axioms coveredSeparatedAt
#print axioms codeOfRanges
end FalsifaiC7.BatchCheck
