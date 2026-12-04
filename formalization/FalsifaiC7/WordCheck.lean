/- Copyright (c) 2026 Zach Sparks (falsIF.ai). MIT.
   Generic finite code checker, with a proof of soundness into BPZ Code.
   No claim of a kernel-only evaluation for large concrete inputs. -/
import ShannonBounds.Layered
import Mathlib.Tactic

namespace FalsifaiC7.WordCheck
open ShannonBounds
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

variable {A : Type*} [Fintype A] [DecidableEq A]

def wordSep {k : Nat} (sep : A → A → Bool) (x y : Fin k → A) : Bool :=
  (List.finRange k).any (fun i => sep (x i) (y i))

theorem wordSep_sound {k : Nat} {sep : A → A → Bool} {x y : Fin k → A}
    (h : wordSep sep x y = true) : ∃ i, sep (x i) (y i) = true := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  exact ⟨i,hi⟩

theorem wordSep_self {k : Nat} {sep : A → A → Bool}
    (hirr : ∀ a, sep a a = false) (x : Fin k → A) : wordSep sep x x = false := by
  simp [wordSep, hirr]

/-- Check both directions to make soundness independent of symmetry assumptions. -/
def pairCheck {T : Type*} (rel : T → T → Bool) : List T → Bool
  | [] => true
  | x :: xs => xs.all (fun y => rel x y && rel y x) && pairCheck rel xs

theorem pairCheck_sound {T : Type*} {rel : T → T → Bool} {xs : List T}
    (h : pairCheck rel xs = true) :
    ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → rel x y = true := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons a rest ih =>
    simp only [pairCheck, Bool.and_eq_true] at h
    intro x hx y hy hne
    rcases List.mem_cons.mp hx with hxa | hxrest
    · rcases List.mem_cons.mp hy with hya | hyrest
      · exact (hne (hxa.trans hya.symm)).elim
      · rw [hxa]
        have hh := List.all_eq_true.mp h.1 y hyrest
        simp only [Bool.and_eq_true] at hh
        exact hh.1
    · rcases List.mem_cons.mp hy with hya | hyrest
      · rw [hya]
        have hh := List.all_eq_true.mp h.1 x hxrest
        simp only [Bool.and_eq_true] at hh
        exact hh.2
      · exact ih h.2 x hxrest y hyrest hne

theorem pairCheck_nodup {T : Type*} {rel : T → T → Bool}
    (hirr : ∀ x, rel x x = false) {xs : List T}
    (h : pairCheck rel xs = true) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [pairCheck, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro ha
    have hh := List.all_eq_true.mp h.1 a ha
    simp only [Bool.and_eq_true] at hh
    have ha' := hh.1
    rw [hirr] at ha'
    exact Bool.false_ne_true ha'

/-- No quadratic deduplication of a concrete code: the checker itself proves
    nodup, and the BPZ Code is constructed directly from the multiset. -/
def codeOfRows {k : Nat} (sep : A → A → Bool)
    (hirr : ∀ a, sep a a = false)
    (xs : List (Fin k → A)) (h : pairCheck (wordSep sep) xs = true) :
    ShannonBounds.Code A sep k where
  C := ⟨(xs : Multiset (Fin k → A)), by
    simpa using pairCheck_nodup (wordSep_self hirr) h⟩
  hsep := by
    intro x hx y hy hne
    rw [Finset.mem_mk, Multiset.mem_coe] at hx hy
    exact wordSep_sound (pairCheck_sound h x hx y hy hne)

/-- Base-n little-endian row encoding; the finite checker operates on the
    decoded words, so no unproved injectivity of a generator is required. -/
def decode (n k : Nat) (hn : 0 < n) (z : Nat) : Fin k → Fin n :=
  fun i => ⟨z / n ^ i.val % n, Nat.mod_lt _ hn⟩

#print axioms pairCheck_sound
#print axioms codeOfRows
end FalsifaiC7.WordCheck
