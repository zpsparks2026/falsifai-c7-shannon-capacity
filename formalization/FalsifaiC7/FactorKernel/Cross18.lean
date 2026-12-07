/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor3
import FalsifaiC7.FactorKernel.Factor7
import FalsifaiC7.FactorKernel.Factor8
import FalsifaiC7.FactorKernel.Factor9
import FalsifaiC7.FactorKernel.Factor11
import FalsifaiC7.FactorKernel.Factor12
import FalsifaiC7.FactorKernel.Factor16
import FalsifaiC7.FactorKernel.Factor19

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck18_1 : crossMaskOK (factorLists 18) (factorLists 1) columns1 = true := by decide +kernel
theorem cross18_1 : crossOK 18 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck18_1)

private theorem maskCheck18_3 : crossMaskOK (factorLists 18) (factorLists 3) columns3 = true := by decide +kernel
theorem cross18_3 : crossOK 18 3 = true := by
  unfold crossOK
  exact crossFromMask cover3 (by rw [columnsEq3]; exact maskCheck18_3)

private theorem maskCheck18_7 : crossMaskOK (factorLists 18) (factorLists 7) columns7 = true := by decide +kernel
theorem cross18_7 : crossOK 18 7 = true := by
  unfold crossOK
  exact crossFromMask cover7 (by rw [columnsEq7]; exact maskCheck18_7)

private theorem maskCheck18_8 : crossMaskOK (factorLists 18) (factorLists 8) columns8 = true := by decide +kernel
theorem cross18_8 : crossOK 18 8 = true := by
  unfold crossOK
  exact crossFromMask cover8 (by rw [columnsEq8]; exact maskCheck18_8)

private theorem maskCheck18_9 : crossMaskOK (factorLists 18) (factorLists 9) columns9 = true := by decide +kernel
theorem cross18_9 : crossOK 18 9 = true := by
  unfold crossOK
  exact crossFromMask cover9 (by rw [columnsEq9]; exact maskCheck18_9)

private theorem maskCheck18_11 : crossMaskOK (factorLists 18) (factorLists 11) columns11 = true := by decide +kernel
theorem cross18_11 : crossOK 18 11 = true := by
  unfold crossOK
  exact crossFromMask cover11 (by rw [columnsEq11]; exact maskCheck18_11)

private theorem maskCheck18_12 : crossMaskOK (factorLists 18) (factorLists 12) columns12 = true := by decide +kernel
theorem cross18_12 : crossOK 18 12 = true := by
  unfold crossOK
  exact crossFromMask cover12 (by rw [columnsEq12]; exact maskCheck18_12)

private theorem maskCheck18_16 : crossMaskOK (factorLists 18) (factorLists 16) columns16 = true := by decide +kernel
theorem cross18_16 : crossOK 18 16 = true := by
  unfold crossOK
  exact crossFromMask cover16 (by rw [columnsEq16]; exact maskCheck18_16)

private theorem maskCheck18_19 : crossMaskOK (factorLists 18) (factorLists 19) columns19 = true := by decide +kernel
theorem cross18_19 : crossOK 18 19 = true := by
  unfold crossOK
  exact crossFromMask cover19 (by rw [columnsEq19]; exact maskCheck18_19)

theorem crossChecks18 : ∀ j : Fin 21, separation 18 j = true → crossOK 18 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 18 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross18_1
  · intro h
    have hf : separation 18 2 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross18_3
  · intro h
    have hf : separation 18 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 18 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 18 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross18_7
  · exact fun _ => cross18_8
  · exact fun _ => cross18_9
  · intro h
    have hf : separation 18 10 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross18_11
  · exact fun _ => cross18_12
  · intro h
    have hf : separation 18 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 18 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 18 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross18_16
  · intro h
    have hf : separation 18 17 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 18 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross18_19
  · intro h
    have hf : separation 18 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks18
end FalsifaiC7.FactorKernel
