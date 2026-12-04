/- Copyright (c) 2026 Zach Sparks (falsIF.ai). MIT.
   Exact bitset acceleration of finite rectangle-code verification.
   The mask and intersection semantics are proved; the concrete large checks
   still use native evaluation. No unverified supplied separation masks. -/
import FalsifaiC7.WordCheck
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Vector.OfFn
import Mathlib.Data.List.Nodup

namespace FalsifaiC7.FastCheck
open ShannonBounds
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

/-- Bit j corresponds to the j-th entry, with the head in bit zero. -/
def mask {T : Type*} (p : T → Bool) : List T → Nat
  | [] => 0
  | x :: xs => (mask p xs <<< 1) ||| (p x).toNat

theorem mask_bit {T : Type*} (p : T → Bool) (xs : List T)
    (i : Nat) (hi : i < xs.length) :
    (mask p xs).testBit i = p (xs[i]'hi) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => cases hp : p a <;> simp [mask, hp]
    | succ i =>
      have hlt : i < rest.length := by simpa using hi
      have hb := ih i hlt
      simp [mask, Nat.testBit_bool_toNat, hb]

/-- Fold intersection, with a supplied initial mask. -/
def meet {T : Type*} (f : T → Nat) (initial : Nat) : List T → Nat
  | [] => initial
  | x :: xs => f x &&& meet f initial xs

theorem meet_bit_true {T : Type*} (f : T → Nat) (initial j : Nat)
    (xs : List T) (hinit : initial.testBit j = true) :
    (∀ x ∈ xs, (f x).testBit j = true) →
      (meet f initial xs).testBit j = true := by
  induction xs with
  | nil => intro _; exact hinit
  | cons a rest ih =>
    intro h
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    have hr := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    simp [meet, ha, hr]

/-- Precompute the conflicting row indices for each coordinate and letter.
    The outer and inner vectors give constant-time table lookup. -/
def columns {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m) : Vector (Vector Nat n) k :=
  Vector.ofFn (fun c => Vector.ofFn
    (fun a => mask (fun y => !(sep a (y c))) rows.toList))

theorem column_bit {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m) (c : Fin k) (a : Fin n)
    (j : Fin m) :
    (columns sep rows)[c.val][a.val].testBit j.val =
      !(sep a (rows[j.val] c)) := by
  have hb := mask_bit (fun y : Fin k → Fin n => !(sep a (y c)))
    rows.toList j.val (by simpa using j.isLt)
  simpa [columns] using hb

/-- The set of indices not separated in any coordinate. -/
def rowMask {n k : Nat} (m : Nat) (cs : Vector (Vector Nat n) k)
    (x : Fin k → Fin n) : Nat :=
  meet (fun c : Fin k => cs[c.val][(x c).val]) (2 ^ m - 1) (List.finRange k)

/-- A certificate is accepted only if every row's sole unseparated index
    is itself. Duplicate rows are therefore rejected as well. -/
def fastCheck {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m) : Bool :=
  let cs := columns sep rows
  (List.finRange m).all (fun i => rowMask m cs rows[i.val] == 2 ^ i.val)

theorem separatedAt {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (rows : Vector (Fin k → Fin n) m)
    (h : fastCheck sep rows = true) (i j : Fin m) (hne : i ≠ j) :
    ∃ c : Fin k, sep (rows[i.val] c) (rows[j.val] c) = true := by
  classical
  by_contra hbad
  have hno : ∀ c : Fin k, sep (rows[i.val] c) (rows[j.val] c) = false := by
    intro c
    cases he : sep (rows[i.val] c) (rows[j.val] c) with
    | false => rfl
    | true => exact (hbad ⟨c, he⟩).elim
  have hb : (rowMask m (columns sep rows) rows[i.val]).testBit j.val = true := by
    unfold rowMask
    apply meet_bit_true
    · simp [j.isLt]
    · intro c _
      rw [column_bit]
      simp [hno c]
  unfold fastCheck at h
  have hh := List.all_eq_true.mp h i (List.mem_finRange i)
  have hs : rowMask m (columns sep rows) rows[i.val] = 2 ^ i.val :=
    by simpa only [Nat.beq_eq_true_eq] using hh
  rw [hs, Nat.testBit_two_pow] at hb
  exact hne (Fin.ext (of_decide_eq_true hb))

theorem vectorNodup {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (hirr : ∀ a, sep a a = false) (rows : Vector (Fin k → Fin n) m)
    (h : fastCheck sep rows = true) : rows.toList.Nodup := by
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
  obtain ⟨c, hc⟩ := separatedAt sep rows h ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
  have he' : rows[i.val]'hi = rows[j.val]'hj := by simpa using he
  change sep ((rows[i.val]'hi) c) ((rows[j.val]'hj) c) = true at hc
  rw [he', hirr] at hc
  contradiction

/-- Soundness: build exactly the BPZ Code from the checked row vector,
    without trusting the generator or quadratic pairwise enumeration. -/
def codeOfVector {n k m : Nat} (sep : Fin n → Fin n → Bool)
    (hirr : ∀ a, sep a a = false) (rows : Vector (Fin k → Fin n) m)
    (h : fastCheck sep rows = true) : ShannonBounds.Code (Fin n) sep k where
  C := ⟨(rows.toList : Multiset (Fin k → Fin n)), by
    simpa using vectorNodup sep hirr rows h⟩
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
    obtain ⟨c, hc⟩ := separatedAt sep rows h ⟨i, hi'⟩ ⟨j, hj'⟩ hn
    change sep ((rows[i]'hi') c) ((rows[j]'hj') c) = true at hc
    rw [he', hf'] at hc
    exact ⟨c, hc⟩

/- Smoke tests: a positive code, a duplicate, a completely confusable code. -/
def smokeRows : Vector (Fin 1 → Fin 3) 3 := Vector.ofFn (fun i _ => i)
def duplicateRows : Vector (Fin 1 → Fin 3) 3 := Vector.ofFn (fun _ _ => 0)
def smokeSep (a b : Fin 3) : Bool := a != b

example : fastCheck smokeSep smokeRows = true := by decide
example : fastCheck smokeSep duplicateRows = false := by decide
example : fastCheck (fun _ _ => false) smokeRows = false := by decide

#print axioms mask_bit
#print axioms separatedAt
#print axioms vectorNodup
#print axioms codeOfVector
end FalsifaiC7.FastCheck
