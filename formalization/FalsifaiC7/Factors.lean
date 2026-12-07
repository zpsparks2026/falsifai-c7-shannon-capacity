/- Copyright (c) 2026 Zach Sparks (falsIF.ai), with upstream data attribution.
   New proof code MIT; explicit factor data CC BY 4.0 subject to upstream notices.
   Uses BPZ BaseC7Data.pairwiseOK_forall and conflict_G5 without modifying BPZ.
   This initial compiler-assisted proof uses native_decide, not a registry-grade
   axiom-free certificate. Compilation pending. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Certificate
import ShannonBounds.BaseC7Data
import ShannonBounds.Layered
import Mathlib.Tactic

namespace FalsifaiC7.Factors
open SimpleGraph ShannonBounds
open ShannonBounds.BaseC7

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

def expectedSizes : Fin 21 → Nat := ![359, 322, 19, 26, 8, 8, 8, 322, 323, 323, 322, 322, 323, 19, 26, 26, 26, 19, 19, 26, 19]

def factorSet (i : Fin 21) : Finset BaseC7.Code :=
  (factorLists i).toFinset

/-- All 21 finite lists pass the upstream one-directional conflict check. -/
theorem allIndependentChecks :
    ∀ i : Fin 21, pairwiseOK (factorLists i) = true :=
  FalsifaiC7.FactorKernel.independenceKernel

theorem allSizes :
    ∀ i : Fin 21, (factorSet i).card = expectedSizes i := by
  intro i
  rw [factorSet, List.toFinset_card_of_nodup (factorListsNodup i)] <;>
    fin_cases i <;> rfl

#print axioms factorListsNodup
#print axioms allSizes

theorem factorIndependent (i : Fin 21) :
    G5.IsIndepSet ↑(factorSet i) := by
  intro x hx y hy hne hadj
  have hx' : x ∈ factorLists i := by simpa [factorSet] using hx
  have hy' : y ∈ factorLists i := by simpa [factorSet] using hy
  have hc := pairwiseOK_forall (allIndependentChecks i) x hx' y hy' hne
  exact Bool.false_ne_true (hc.symm.trans hadj.2)

theorem crossChecks :
    ∀ i j : Fin 21, separation i j = true → crossOK i j = true :=
  FalsifaiC7.FactorKernel.crossKernel

theorem crossSound (i j : Fin 21) (h : separation i j = true) :
    Sep G5 (factorSet i) (factorSet j) := by
  intro x hx y hy hc
  have hx' : x ∈ factorLists i := by simpa [factorSet] using hx
  have hy' : y ∈ factorLists j := by simpa [factorSet] using hy
  have h1 := List.all_eq_true.mp (crossChecks i j h) x hx'
  have h2 := List.all_eq_true.mp h1 y hy'
  have hw : wconf x y = false := by simpa using h2
  exact Bool.false_ne_true (hw.symm.trans ((conflict_G5 x y).mp hc))

def realisation : Realisation (Fin 21) separation G5 where
  P := factorSet
  hindep := factorIndependent
  hsep := crossSound

#print axioms factorIndependent
#print axioms crossSound
#print axioms realisation
end FalsifaiC7.Factors
