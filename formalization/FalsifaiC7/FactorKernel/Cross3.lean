/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor2
import FalsifaiC7.FactorKernel.Factor6
import FalsifaiC7.FactorKernel.Factor7
import FalsifaiC7.FactorKernel.Factor10
import FalsifaiC7.FactorKernel.Factor11
import FalsifaiC7.FactorKernel.Factor13
import FalsifaiC7.FactorKernel.Factor17
import FalsifaiC7.FactorKernel.Factor18
import FalsifaiC7.FactorKernel.Factor20

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck3_1 : crossMaskOK (factorLists 3) (factorLists 1) columns1 = true := by decide +kernel
theorem cross3_1 : crossOK 3 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck3_1)

private theorem maskCheck3_2 : crossMaskOK (factorLists 3) (factorLists 2) columns2 = true := by decide +kernel
theorem cross3_2 : crossOK 3 2 = true := by
  unfold crossOK
  exact crossFromMask cover2 (by rw [columnsEq2]; exact maskCheck3_2)

private theorem maskCheck3_6 : crossMaskOK (factorLists 3) (factorLists 6) columns6 = true := by decide +kernel
theorem cross3_6 : crossOK 3 6 = true := by
  unfold crossOK
  exact crossFromMask cover6 (by rw [columnsEq6]; exact maskCheck3_6)

private theorem maskCheck3_7 : crossMaskOK (factorLists 3) (factorLists 7) columns7 = true := by decide +kernel
theorem cross3_7 : crossOK 3 7 = true := by
  unfold crossOK
  exact crossFromMask cover7 (by rw [columnsEq7]; exact maskCheck3_7)

private theorem maskCheck3_10 : crossMaskOK (factorLists 3) (factorLists 10) columns10 = true := by decide +kernel
theorem cross3_10 : crossOK 3 10 = true := by
  unfold crossOK
  exact crossFromMask cover10 (by rw [columnsEq10]; exact maskCheck3_10)

private theorem maskCheck3_11 : crossMaskOK (factorLists 3) (factorLists 11) columns11 = true := by decide +kernel
theorem cross3_11 : crossOK 3 11 = true := by
  unfold crossOK
  exact crossFromMask cover11 (by rw [columnsEq11]; exact maskCheck3_11)

private theorem maskCheck3_13 : crossMaskOK (factorLists 3) (factorLists 13) columns13 = true := by decide +kernel
theorem cross3_13 : crossOK 3 13 = true := by
  unfold crossOK
  exact crossFromMask cover13 (by rw [columnsEq13]; exact maskCheck3_13)

private theorem maskCheck3_17 : crossMaskOK (factorLists 3) (factorLists 17) columns17 = true := by decide +kernel
theorem cross3_17 : crossOK 3 17 = true := by
  unfold crossOK
  exact crossFromMask cover17 (by rw [columnsEq17]; exact maskCheck3_17)

private theorem maskCheck3_18 : crossMaskOK (factorLists 3) (factorLists 18) columns18 = true := by decide +kernel
theorem cross3_18 : crossOK 3 18 = true := by
  unfold crossOK
  exact crossFromMask cover18 (by rw [columnsEq18]; exact maskCheck3_18)

private theorem maskCheck3_20 : crossMaskOK (factorLists 3) (factorLists 20) columns20 = true := by decide +kernel
theorem cross3_20 : crossOK 3 20 = true := by
  unfold crossOK
  exact crossFromMask cover20 (by rw [columnsEq20]; exact maskCheck3_20)

theorem crossChecks3 : ∀ j : Fin 21, separation 3 j = true → crossOK 3 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 3 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross3_1
  · exact fun _ => cross3_2
  · intro h
    have hf : separation 3 3 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 3 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 3 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross3_6
  · exact fun _ => cross3_7
  · intro h
    have hf : separation 3 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 3 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross3_10
  · exact fun _ => cross3_11
  · intro h
    have hf : separation 3 12 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross3_13
  · intro h
    have hf : separation 3 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 3 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 3 16 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross3_17
  · exact fun _ => cross3_18
  · intro h
    have hf : separation 3 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross3_20
#print axioms crossChecks3
end FalsifaiC7.FactorKernel
