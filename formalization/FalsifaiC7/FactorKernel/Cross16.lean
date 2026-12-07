/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor2
import FalsifaiC7.FactorKernel.Factor7
import FalsifaiC7.FactorKernel.Factor10
import FalsifaiC7.FactorKernel.Factor11
import FalsifaiC7.FactorKernel.Factor17
import FalsifaiC7.FactorKernel.Factor18
import FalsifaiC7.FactorKernel.Factor20

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck16_1 : crossMaskOK (factorLists 16) (factorLists 1) columns1 = true := by decide +kernel
theorem cross16_1 : crossOK 16 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck16_1)

private theorem maskCheck16_2 : crossMaskOK (factorLists 16) (factorLists 2) columns2 = true := by decide +kernel
theorem cross16_2 : crossOK 16 2 = true := by
  unfold crossOK
  exact crossFromMask cover2 (by rw [columnsEq2]; exact maskCheck16_2)

private theorem maskCheck16_7 : crossMaskOK (factorLists 16) (factorLists 7) columns7 = true := by decide +kernel
theorem cross16_7 : crossOK 16 7 = true := by
  unfold crossOK
  exact crossFromMask cover7 (by rw [columnsEq7]; exact maskCheck16_7)

private theorem maskCheck16_10 : crossMaskOK (factorLists 16) (factorLists 10) columns10 = true := by decide +kernel
theorem cross16_10 : crossOK 16 10 = true := by
  unfold crossOK
  exact crossFromMask cover10 (by rw [columnsEq10]; exact maskCheck16_10)

private theorem maskCheck16_11 : crossMaskOK (factorLists 16) (factorLists 11) columns11 = true := by decide +kernel
theorem cross16_11 : crossOK 16 11 = true := by
  unfold crossOK
  exact crossFromMask cover11 (by rw [columnsEq11]; exact maskCheck16_11)

private theorem maskCheck16_17 : crossMaskOK (factorLists 16) (factorLists 17) columns17 = true := by decide +kernel
theorem cross16_17 : crossOK 16 17 = true := by
  unfold crossOK
  exact crossFromMask cover17 (by rw [columnsEq17]; exact maskCheck16_17)

private theorem maskCheck16_18 : crossMaskOK (factorLists 16) (factorLists 18) columns18 = true := by decide +kernel
theorem cross16_18 : crossOK 16 18 = true := by
  unfold crossOK
  exact crossFromMask cover18 (by rw [columnsEq18]; exact maskCheck16_18)

private theorem maskCheck16_20 : crossMaskOK (factorLists 16) (factorLists 20) columns20 = true := by decide +kernel
theorem cross16_20 : crossOK 16 20 = true := by
  unfold crossOK
  exact crossFromMask cover20 (by rw [columnsEq20]; exact maskCheck16_20)

theorem crossChecks16 : ∀ j : Fin 21, separation 16 j = true → crossOK 16 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 16 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross16_1
  · exact fun _ => cross16_2
  · intro h
    have hf : separation 16 3 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 16 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 16 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 16 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross16_7
  · intro h
    have hf : separation 16 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 16 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross16_10
  · exact fun _ => cross16_11
  · intro h
    have hf : separation 16 12 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 16 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 16 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 16 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 16 16 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross16_17
  · exact fun _ => cross16_18
  · intro h
    have hf : separation 16 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross16_20
#print axioms crossChecks16
end FalsifaiC7.FactorKernel
