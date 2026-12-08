/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT.
   Candidate indexed-list reflection to replace expensive dependent per-row
   elaboration. Every word is checked against full-book label/column masks.
   No native decision axiom and no trusted generator assertion. -/
import FalsifaiC7.BatchCheck

namespace FalsifaiC7.IndexedScan
open ShannonBounds FalsifaiC7.FastCheck FalsifaiC7.BatchCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def scan {A : Type*} (p : Nat → A → Bool) (start : Nat) : List A → Bool
  | [] => true
  | x :: xs => p start x && scan p (start + 1) xs

theorem scan_append {A : Type*} (p : Nat → A → Bool) (start : Nat)
    (xs ys : List A) :
    scan p start (xs ++ ys) =
      (scan p start xs && scan p (start + xs.length) ys) := by
  induction xs generalizing start with
  | nil => simp [scan]
  | cons x rest ih =>
    have he : start + 1 + rest.length = start + (rest.length + 1) := by omega
    simp only [List.cons_append, scan, ih, List.length_cons, he, Bool.and_assoc]

/-- Bounded scans compose at exactly the checked next index. -/
theorem joinScan {A : Type*} (p : Nat → A → Bool) (start mid : Nat)
    (xs ys : List A) (hmid : start + xs.length = mid)
    (hx : scan p start xs = true) (hy : scan p mid ys = true) :
    scan p start (xs ++ ys) = true := by
  rw [scan_append, hx, hmid, hy] <;> rfl

theorem scan_get {A : Type*} (p : Nat → A → Bool) (start : Nat)
    (xs : List A) (i : Nat) (hi : i < xs.length)
    (h : scan p start xs = true) :
    p (start + i) (xs[i]'hi) = true := by
  induction xs generalizing start i with
  | nil => simp at hi
  | cons x rest ih =>
    simp only [scan, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hh := ih (start + 1) j hj h.2
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

/-- The checked membership bits and the full-book row conflict mask. -/
def wordCheck {n k : Nat} (m : Nat) (labels cs : Vector (Vector Nat n) k)
    (i : Nat) (x : Fin k → Fin n) : Bool :=
  (List.finRange k).all (fun c => labels[c.val][(x c).val].testBit i) &&
    (rowMask m cs x == 2 ^ i)

/-- Transport a scan of the exact source list to the existing proven RangeOK
    interface. This is not an axiom or an alternative graph definition.
    The row lookup identity and every bit check are explicit hypotheses. -/
theorem rangeFromScan {A : Type*} {n k m : Nat}
    (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m) (labels : Vector (Vector Nat n) k)
    (xs : List A) (f : A → Fin k → Fin n) (hlen : xs.length = m)
    (hrows : ∀ i : Fin m, rows[i.val] =
      f (xs[i.val]'(by rw [hlen]; exact i.isLt)))
    (hscan : scan (fun i a => wordCheck m labels
      (columnsFromLabels sep labels) i (f a)) 0 xs = true) :
    RangeOK sep rows labels 0 m := by
  intro i _ _
  have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
  have hh := scan_get (fun j a => wordCheck m labels
      (columnsFromLabels sep labels) j (f a)) 0 xs i.val hi hscan
  simp only [Nat.zero_add, wordCheck, Bool.and_eq_true, Nat.beq_eq_true_eq] at hh
  let P : (Fin k → Fin n) → Prop := fun w =>
    (∀ c : Fin k, labels[c.val][(w c).val].testBit i.val = true) ∧
      rowMask m (columnsFromLabels sep labels) w = 2 ^ i.val
  have ht : P (f (xs[i.val]'hi)) :=
    ⟨fun c => List.all_eq_true.mp hh.1 c (List.mem_finRange c), hh.2⟩
  exact Eq.mpr (congrArg P (hrows i)) ht

/- Negative controls: a changed index must not pass. -/
example : scan (fun i (x : Nat) => i == x) 0 [0,1,2] = true := by decide +kernel
example : scan (fun i (x : Nat) => i == x) 0 [0,2,2] = false := by decide +kernel
example : scan (fun i (x : Nat) => i == x) 1 [0,1,2] = false := by decide +kernel

#print axioms scan_append
#print axioms joinScan
#print axioms scan_get
#print axioms rangeFromScan
end FalsifaiC7.IndexedScan
