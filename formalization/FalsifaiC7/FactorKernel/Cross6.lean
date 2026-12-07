/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor0
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor3
import FalsifaiC7.FactorKernel.Factor10
import FalsifaiC7.FactorKernel.Factor12

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck6_0 : crossMaskOK (factorLists 6) (factorLists 0) columns0 = true := by decide +kernel
theorem cross6_0 : crossOK 6 0 = true := by
  unfold crossOK
  exact crossFromMask cover0 (by rw [columnsEq0]; exact maskCheck6_0)

private theorem maskCheck6_1 : crossMaskOK (factorLists 6) (factorLists 1) columns1 = true := by decide +kernel
theorem cross6_1 : crossOK 6 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck6_1)

private theorem maskCheck6_3 : crossMaskOK (factorLists 6) (factorLists 3) columns3 = true := by decide +kernel
theorem cross6_3 : crossOK 6 3 = true := by
  unfold crossOK
  exact crossFromMask cover3 (by rw [columnsEq3]; exact maskCheck6_3)

private theorem maskCheck6_10 : crossMaskOK (factorLists 6) (factorLists 10) columns10 = true := by decide +kernel
theorem cross6_10 : crossOK 6 10 = true := by
  unfold crossOK
  exact crossFromMask cover10 (by rw [columnsEq10]; exact maskCheck6_10)

private theorem maskCheck6_12 : crossMaskOK (factorLists 6) (factorLists 12) columns12 = true := by decide +kernel
theorem cross6_12 : crossOK 6 12 = true := by
  unfold crossOK
  exact crossFromMask cover12 (by rw [columnsEq12]; exact maskCheck6_12)

theorem crossChecks6 : ∀ j : Fin 21, separation 6 j = true → crossOK 6 j = true := by
  intro j
  fin_cases j
  · exact fun _ => cross6_0
  · exact fun _ => cross6_1
  · intro h
    have hf : separation 6 2 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross6_3
  · intro h
    have hf : separation 6 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 7 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross6_10
  · intro h
    have hf : separation 6 11 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross6_12
  · intro h
    have hf : separation 6 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 16 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 17 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 6 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks6
end FalsifaiC7.FactorKernel
