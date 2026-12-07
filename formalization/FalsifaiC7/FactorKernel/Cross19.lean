/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor2
import FalsifaiC7.FactorKernel.Factor7
import FalsifaiC7.FactorKernel.Factor10
import FalsifaiC7.FactorKernel.Factor11
import FalsifaiC7.FactorKernel.Factor17
import FalsifaiC7.FactorKernel.Factor18

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck19_1 : crossMaskOK (factorLists 19) (factorLists 1) columns1 = true := by decide +kernel
theorem cross19_1 : crossOK 19 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck19_1)

private theorem maskCheck19_2 : crossMaskOK (factorLists 19) (factorLists 2) columns2 = true := by decide +kernel
theorem cross19_2 : crossOK 19 2 = true := by
  unfold crossOK
  exact crossFromMask cover2 (by rw [columnsEq2]; exact maskCheck19_2)

private theorem maskCheck19_7 : crossMaskOK (factorLists 19) (factorLists 7) columns7 = true := by decide +kernel
theorem cross19_7 : crossOK 19 7 = true := by
  unfold crossOK
  exact crossFromMask cover7 (by rw [columnsEq7]; exact maskCheck19_7)

private theorem maskCheck19_10 : crossMaskOK (factorLists 19) (factorLists 10) columns10 = true := by decide +kernel
theorem cross19_10 : crossOK 19 10 = true := by
  unfold crossOK
  exact crossFromMask cover10 (by rw [columnsEq10]; exact maskCheck19_10)

private theorem maskCheck19_11 : crossMaskOK (factorLists 19) (factorLists 11) columns11 = true := by decide +kernel
theorem cross19_11 : crossOK 19 11 = true := by
  unfold crossOK
  exact crossFromMask cover11 (by rw [columnsEq11]; exact maskCheck19_11)

private theorem maskCheck19_17 : crossMaskOK (factorLists 19) (factorLists 17) columns17 = true := by decide +kernel
theorem cross19_17 : crossOK 19 17 = true := by
  unfold crossOK
  exact crossFromMask cover17 (by rw [columnsEq17]; exact maskCheck19_17)

private theorem maskCheck19_18 : crossMaskOK (factorLists 19) (factorLists 18) columns18 = true := by decide +kernel
theorem cross19_18 : crossOK 19 18 = true := by
  unfold crossOK
  exact crossFromMask cover18 (by rw [columnsEq18]; exact maskCheck19_18)

theorem crossChecks19 : ∀ j : Fin 21, separation 19 j = true → crossOK 19 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 19 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross19_1
  · exact fun _ => cross19_2
  · intro h
    have hf : separation 19 3 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 19 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 19 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 19 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross19_7
  · intro h
    have hf : separation 19 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 19 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross19_10
  · exact fun _ => cross19_11
  · intro h
    have hf : separation 19 12 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 19 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 19 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 19 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 19 16 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross19_17
  · exact fun _ => cross19_18
  · intro h
    have hf : separation 19 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 19 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks19
end FalsifaiC7.FactorKernel
