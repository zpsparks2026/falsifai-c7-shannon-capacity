/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor2
import FalsifaiC7.FactorKernel.Factor7
import FalsifaiC7.FactorKernel.Factor10
import FalsifaiC7.FactorKernel.Factor11
import FalsifaiC7.FactorKernel.Factor17

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck14_1 : crossMaskOK (factorLists 14) (factorLists 1) columns1 = true := by decide +kernel
theorem cross14_1 : crossOK 14 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck14_1)

private theorem maskCheck14_2 : crossMaskOK (factorLists 14) (factorLists 2) columns2 = true := by decide +kernel
theorem cross14_2 : crossOK 14 2 = true := by
  unfold crossOK
  exact crossFromMask cover2 (by rw [columnsEq2]; exact maskCheck14_2)

private theorem maskCheck14_7 : crossMaskOK (factorLists 14) (factorLists 7) columns7 = true := by decide +kernel
theorem cross14_7 : crossOK 14 7 = true := by
  unfold crossOK
  exact crossFromMask cover7 (by rw [columnsEq7]; exact maskCheck14_7)

private theorem maskCheck14_10 : crossMaskOK (factorLists 14) (factorLists 10) columns10 = true := by decide +kernel
theorem cross14_10 : crossOK 14 10 = true := by
  unfold crossOK
  exact crossFromMask cover10 (by rw [columnsEq10]; exact maskCheck14_10)

private theorem maskCheck14_11 : crossMaskOK (factorLists 14) (factorLists 11) columns11 = true := by decide +kernel
theorem cross14_11 : crossOK 14 11 = true := by
  unfold crossOK
  exact crossFromMask cover11 (by rw [columnsEq11]; exact maskCheck14_11)

private theorem maskCheck14_17 : crossMaskOK (factorLists 14) (factorLists 17) columns17 = true := by decide +kernel
theorem cross14_17 : crossOK 14 17 = true := by
  unfold crossOK
  exact crossFromMask cover17 (by rw [columnsEq17]; exact maskCheck14_17)

theorem crossChecks14 : ∀ j : Fin 21, separation 14 j = true → crossOK 14 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 14 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross14_1
  · exact fun _ => cross14_2
  · intro h
    have hf : separation 14 3 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross14_7
  · intro h
    have hf : separation 14 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross14_10
  · exact fun _ => cross14_11
  · intro h
    have hf : separation 14 12 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 16 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross14_17
  · intro h
    have hf : separation 14 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 14 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks14
end FalsifaiC7.FactorKernel
