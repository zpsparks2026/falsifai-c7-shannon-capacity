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

private theorem maskCheck15_1 : crossMaskOK (factorLists 15) (factorLists 1) columns1 = true := by decide +kernel
theorem cross15_1 : crossOK 15 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck15_1)

private theorem maskCheck15_2 : crossMaskOK (factorLists 15) (factorLists 2) columns2 = true := by decide +kernel
theorem cross15_2 : crossOK 15 2 = true := by
  unfold crossOK
  exact crossFromMask cover2 (by rw [columnsEq2]; exact maskCheck15_2)

private theorem maskCheck15_7 : crossMaskOK (factorLists 15) (factorLists 7) columns7 = true := by decide +kernel
theorem cross15_7 : crossOK 15 7 = true := by
  unfold crossOK
  exact crossFromMask cover7 (by rw [columnsEq7]; exact maskCheck15_7)

private theorem maskCheck15_10 : crossMaskOK (factorLists 15) (factorLists 10) columns10 = true := by decide +kernel
theorem cross15_10 : crossOK 15 10 = true := by
  unfold crossOK
  exact crossFromMask cover10 (by rw [columnsEq10]; exact maskCheck15_10)

private theorem maskCheck15_11 : crossMaskOK (factorLists 15) (factorLists 11) columns11 = true := by decide +kernel
theorem cross15_11 : crossOK 15 11 = true := by
  unfold crossOK
  exact crossFromMask cover11 (by rw [columnsEq11]; exact maskCheck15_11)

private theorem maskCheck15_17 : crossMaskOK (factorLists 15) (factorLists 17) columns17 = true := by decide +kernel
theorem cross15_17 : crossOK 15 17 = true := by
  unfold crossOK
  exact crossFromMask cover17 (by rw [columnsEq17]; exact maskCheck15_17)

theorem crossChecks15 : ∀ j : Fin 21, separation 15 j = true → crossOK 15 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 15 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross15_1
  · exact fun _ => cross15_2
  · intro h
    have hf : separation 15 3 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross15_7
  · intro h
    have hf : separation 15 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross15_10
  · exact fun _ => cross15_11
  · intro h
    have hf : separation 15 12 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 16 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross15_17
  · intro h
    have hf : separation 15 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 15 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks15
end FalsifaiC7.FactorKernel
