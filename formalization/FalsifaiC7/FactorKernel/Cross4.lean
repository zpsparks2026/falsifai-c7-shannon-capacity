/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor0
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor10
import FalsifaiC7.FactorKernel.Factor12

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck4_0 : crossMaskOK (factorLists 4) (factorLists 0) columns0 = true := by decide +kernel
theorem cross4_0 : crossOK 4 0 = true := by
  unfold crossOK
  exact crossFromMask cover0 (by rw [columnsEq0]; exact maskCheck4_0)

private theorem maskCheck4_1 : crossMaskOK (factorLists 4) (factorLists 1) columns1 = true := by decide +kernel
theorem cross4_1 : crossOK 4 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck4_1)

private theorem maskCheck4_10 : crossMaskOK (factorLists 4) (factorLists 10) columns10 = true := by decide +kernel
theorem cross4_10 : crossOK 4 10 = true := by
  unfold crossOK
  exact crossFromMask cover10 (by rw [columnsEq10]; exact maskCheck4_10)

private theorem maskCheck4_12 : crossMaskOK (factorLists 4) (factorLists 12) columns12 = true := by decide +kernel
theorem cross4_12 : crossOK 4 12 = true := by
  unfold crossOK
  exact crossFromMask cover12 (by rw [columnsEq12]; exact maskCheck4_12)

theorem crossChecks4 : ∀ j : Fin 21, separation 4 j = true → crossOK 4 j = true := by
  intro j
  fin_cases j
  · exact fun _ => cross4_0
  · exact fun _ => cross4_1
  · intro h
    have hf : separation 4 2 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 3 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 7 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross4_10
  · intro h
    have hf : separation 4 11 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross4_12
  · intro h
    have hf : separation 4 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 16 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 17 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 4 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks4
end FalsifaiC7.FactorKernel
