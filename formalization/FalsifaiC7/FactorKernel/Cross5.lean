/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor0
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor2
import FalsifaiC7.FactorKernel.Factor7
import FalsifaiC7.FactorKernel.Factor8
import FalsifaiC7.FactorKernel.Factor9
import FalsifaiC7.FactorKernel.Factor10
import FalsifaiC7.FactorKernel.Factor11
import FalsifaiC7.FactorKernel.Factor12

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck5_0 : crossMaskOK (factorLists 5) (factorLists 0) columns0 = true := by decide +kernel
theorem cross5_0 : crossOK 5 0 = true := by
  unfold crossOK
  exact crossFromMask cover0 (by rw [columnsEq0]; exact maskCheck5_0)

private theorem maskCheck5_1 : crossMaskOK (factorLists 5) (factorLists 1) columns1 = true := by decide +kernel
theorem cross5_1 : crossOK 5 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck5_1)

private theorem maskCheck5_2 : crossMaskOK (factorLists 5) (factorLists 2) columns2 = true := by decide +kernel
theorem cross5_2 : crossOK 5 2 = true := by
  unfold crossOK
  exact crossFromMask cover2 (by rw [columnsEq2]; exact maskCheck5_2)

private theorem maskCheck5_7 : crossMaskOK (factorLists 5) (factorLists 7) columns7 = true := by decide +kernel
theorem cross5_7 : crossOK 5 7 = true := by
  unfold crossOK
  exact crossFromMask cover7 (by rw [columnsEq7]; exact maskCheck5_7)

private theorem maskCheck5_8 : crossMaskOK (factorLists 5) (factorLists 8) columns8 = true := by decide +kernel
theorem cross5_8 : crossOK 5 8 = true := by
  unfold crossOK
  exact crossFromMask cover8 (by rw [columnsEq8]; exact maskCheck5_8)

private theorem maskCheck5_9 : crossMaskOK (factorLists 5) (factorLists 9) columns9 = true := by decide +kernel
theorem cross5_9 : crossOK 5 9 = true := by
  unfold crossOK
  exact crossFromMask cover9 (by rw [columnsEq9]; exact maskCheck5_9)

private theorem maskCheck5_10 : crossMaskOK (factorLists 5) (factorLists 10) columns10 = true := by decide +kernel
theorem cross5_10 : crossOK 5 10 = true := by
  unfold crossOK
  exact crossFromMask cover10 (by rw [columnsEq10]; exact maskCheck5_10)

private theorem maskCheck5_11 : crossMaskOK (factorLists 5) (factorLists 11) columns11 = true := by decide +kernel
theorem cross5_11 : crossOK 5 11 = true := by
  unfold crossOK
  exact crossFromMask cover11 (by rw [columnsEq11]; exact maskCheck5_11)

private theorem maskCheck5_12 : crossMaskOK (factorLists 5) (factorLists 12) columns12 = true := by decide +kernel
theorem cross5_12 : crossOK 5 12 = true := by
  unfold crossOK
  exact crossFromMask cover12 (by rw [columnsEq12]; exact maskCheck5_12)

theorem crossChecks5 : ∀ j : Fin 21, separation 5 j = true → crossOK 5 j = true := by
  intro j
  fin_cases j
  · exact fun _ => cross5_0
  · exact fun _ => cross5_1
  · exact fun _ => cross5_2
  · intro h
    have hf : separation 5 3 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross5_7
  · exact fun _ => cross5_8
  · exact fun _ => cross5_9
  · exact fun _ => cross5_10
  · exact fun _ => cross5_11
  · exact fun _ => cross5_12
  · intro h
    have hf : separation 5 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 16 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 17 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 5 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks5
end FalsifaiC7.FactorKernel
