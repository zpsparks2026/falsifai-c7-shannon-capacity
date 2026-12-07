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

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck20_1 : crossMaskOK (factorLists 20) (factorLists 1) columns1 = true := by decide +kernel
theorem cross20_1 : crossOK 20 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck20_1)

private theorem maskCheck20_3 : crossMaskOK (factorLists 20) (factorLists 3) columns3 = true := by decide +kernel
theorem cross20_3 : crossOK 20 3 = true := by
  unfold crossOK
  exact crossFromMask cover3 (by rw [columnsEq3]; exact maskCheck20_3)

private theorem maskCheck20_7 : crossMaskOK (factorLists 20) (factorLists 7) columns7 = true := by decide +kernel
theorem cross20_7 : crossOK 20 7 = true := by
  unfold crossOK
  exact crossFromMask cover7 (by rw [columnsEq7]; exact maskCheck20_7)

private theorem maskCheck20_8 : crossMaskOK (factorLists 20) (factorLists 8) columns8 = true := by decide +kernel
theorem cross20_8 : crossOK 20 8 = true := by
  unfold crossOK
  exact crossFromMask cover8 (by rw [columnsEq8]; exact maskCheck20_8)

private theorem maskCheck20_9 : crossMaskOK (factorLists 20) (factorLists 9) columns9 = true := by decide +kernel
theorem cross20_9 : crossOK 20 9 = true := by
  unfold crossOK
  exact crossFromMask cover9 (by rw [columnsEq9]; exact maskCheck20_9)

private theorem maskCheck20_11 : crossMaskOK (factorLists 20) (factorLists 11) columns11 = true := by decide +kernel
theorem cross20_11 : crossOK 20 11 = true := by
  unfold crossOK
  exact crossFromMask cover11 (by rw [columnsEq11]; exact maskCheck20_11)

private theorem maskCheck20_12 : crossMaskOK (factorLists 20) (factorLists 12) columns12 = true := by decide +kernel
theorem cross20_12 : crossOK 20 12 = true := by
  unfold crossOK
  exact crossFromMask cover12 (by rw [columnsEq12]; exact maskCheck20_12)

private theorem maskCheck20_16 : crossMaskOK (factorLists 20) (factorLists 16) columns16 = true := by decide +kernel
theorem cross20_16 : crossOK 20 16 = true := by
  unfold crossOK
  exact crossFromMask cover16 (by rw [columnsEq16]; exact maskCheck20_16)

theorem crossChecks20 : ∀ j : Fin 21, separation 20 j = true → crossOK 20 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 20 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross20_1
  · intro h
    have hf : separation 20 2 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross20_3
  · intro h
    have hf : separation 20 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 20 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 20 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross20_7
  · exact fun _ => cross20_8
  · exact fun _ => cross20_9
  · intro h
    have hf : separation 20 10 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross20_11
  · exact fun _ => cross20_12
  · intro h
    have hf : separation 20 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 20 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 20 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross20_16
  · intro h
    have hf : separation 20 17 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 20 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 20 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 20 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks20
end FalsifaiC7.FactorKernel
