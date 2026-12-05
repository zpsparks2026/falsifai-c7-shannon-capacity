/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT.
   Transport concrete physical token sets to aligned graph powers.
   Empty sets at unused widths ensure the same finite alphabet can be
   used for each coordinate of the heterogeneous terminal code. -/
import FalsifaiC7.Assembly
import FalsifaiC7.TerminalBridge

namespace FalsifaiC7.TokenTransport
open ShannonBounds SimpleGraph FalsifaiC7.Gadget FalsifaiC7.Assembly
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

def resizeBlock {k l : Nat} (h : k = l) (R : Block k) : Block l := h ▸ R
theorem resizeBlockWeight {k l : Nat} (h : k = l) (R : Block k) (a : Letter) :
    (resizeBlock h R).w a = R.w a := by cases h; rfl

def resizeSet {k l : Nat} (h : k = l) (S : Finset (Fin k → BaseC7.Code)) :
    Finset (Fin l → BaseC7.Code) := h ▸ S

def pad (k : Nat) {l : Nat} (S : Finset (Fin l → BaseC7.Code)) :
    Finset (Fin k → BaseC7.Code) :=
  if h : l = k then resizeSet h S else ∅

theorem padIndependent {l : Nat} {S : Finset (Fin l → BaseC7.Code)}
    (h : (strongPower G5 l).IsIndepSet ↑S) (k : Nat) :
    (strongPower G5 k).IsIndepSet ↑(pad k S) := by
  by_cases he : l = k
  · subst k
    simpa [pad,resizeSet] using h
  · simp [pad,he]

theorem padSep {l : Nat} {S T : Finset (Fin l → BaseC7.Code)}
    (h : ShannonBounds.Sep (strongPower G5 l) S T) (k : Nat) :
    ShannonBounds.Sep (strongPower G5 k) (pad k S) (pad k T) := by
  by_cases he : l = k
  · subst k
    simpa [pad,resizeSet] using h
  · simp [pad,he,ShannonBounds.Sep]

theorem padCard (k : Nat) {l : Nat} (S : Finset (Fin l → BaseC7.Code)) :
    (pad k S).card = if l = k then S.card else 0 := by
  by_cases he : l = k
  · subst k
    simp [pad,resizeSet]
  · simp [pad,he]

/-- All flattening uses the existing BPZ graph isomorphisms. -/
def toCycleIso (k : Nat) : strongPower G5 k ≃g strongPower (cycleGraph 7) (5*k) := by
  rw [← CapC7.Cyc_eq_cycleGraph]
  exact (strongPower_congr CapC7.G5_iso k).trans (strongPower_mul_iso Cyc7 5 k).symm

def resizeCycle {A : Type*} [Fintype A] {sep : A → A → Bool} {m n : Nat}
    (h : m = n) (R : Realisation A sep (strongPower (cycleGraph 7) m)) :
    Realisation A sep (strongPower (cycleGraph 7) n) := h ▸ R

theorem resizeCycleWeight {A : Type*} [Fintype A] {sep : A → A → Bool} {m n : Nat}
    (h : m = n) (R : Realisation A sep (strongPower (cycleGraph 7) m)) (a : A) :
    (resizeCycle h R).w a = R.w a := by cases h; rfl

#print axioms padIndependent
#print axioms padSep
#print axioms toCycleIso
end FalsifaiC7.TokenTransport
