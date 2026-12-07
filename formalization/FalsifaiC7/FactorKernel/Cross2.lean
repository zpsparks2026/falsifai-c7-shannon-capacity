/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor3
import FalsifaiC7.FactorKernel.Factor5
import FalsifaiC7.FactorKernel.Factor7
import FalsifaiC7.FactorKernel.Factor8
import FalsifaiC7.FactorKernel.Factor9
import FalsifaiC7.FactorKernel.Factor11
import FalsifaiC7.FactorKernel.Factor12
import FalsifaiC7.FactorKernel.Factor14
import FalsifaiC7.FactorKernel.Factor15
import FalsifaiC7.FactorKernel.Factor16
import FalsifaiC7.FactorKernel.Factor19

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem maskCheck2_1 : crossMaskOK (factorLists 2) (factorLists 1) columns1 = true := by decide +kernel
theorem cross2_1 : crossOK 2 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck2_1)

private theorem maskCheck2_3 : crossMaskOK (factorLists 2) (factorLists 3) columns3 = true := by decide +kernel
theorem cross2_3 : crossOK 2 3 = true := by
  unfold crossOK
  exact crossFromMask cover3 (by rw [columnsEq3]; exact maskCheck2_3)

private theorem maskCheck2_5 : crossMaskOK (factorLists 2) (factorLists 5) columns5 = true := by decide +kernel
theorem cross2_5 : crossOK 2 5 = true := by
  unfold crossOK
  exact crossFromMask cover5 (by rw [columnsEq5]; exact maskCheck2_5)

private theorem maskCheck2_7 : crossMaskOK (factorLists 2) (factorLists 7) columns7 = true := by decide +kernel
theorem cross2_7 : crossOK 2 7 = true := by
  unfold crossOK
  exact crossFromMask cover7 (by rw [columnsEq7]; exact maskCheck2_7)

private theorem maskCheck2_8 : crossMaskOK (factorLists 2) (factorLists 8) columns8 = true := by decide +kernel
theorem cross2_8 : crossOK 2 8 = true := by
  unfold crossOK
  exact crossFromMask cover8 (by rw [columnsEq8]; exact maskCheck2_8)

private theorem maskCheck2_9 : crossMaskOK (factorLists 2) (factorLists 9) columns9 = true := by decide +kernel
theorem cross2_9 : crossOK 2 9 = true := by
  unfold crossOK
  exact crossFromMask cover9 (by rw [columnsEq9]; exact maskCheck2_9)

private theorem maskCheck2_11 : crossMaskOK (factorLists 2) (factorLists 11) columns11 = true := by decide +kernel
theorem cross2_11 : crossOK 2 11 = true := by
  unfold crossOK
  exact crossFromMask cover11 (by rw [columnsEq11]; exact maskCheck2_11)

private theorem maskCheck2_12 : crossMaskOK (factorLists 2) (factorLists 12) columns12 = true := by decide +kernel
theorem cross2_12 : crossOK 2 12 = true := by
  unfold crossOK
  exact crossFromMask cover12 (by rw [columnsEq12]; exact maskCheck2_12)

private theorem maskCheck2_14 : crossMaskOK (factorLists 2) (factorLists 14) columns14 = true := by decide +kernel
theorem cross2_14 : crossOK 2 14 = true := by
  unfold crossOK
  exact crossFromMask cover14 (by rw [columnsEq14]; exact maskCheck2_14)

private theorem maskCheck2_15 : crossMaskOK (factorLists 2) (factorLists 15) columns15 = true := by decide +kernel
theorem cross2_15 : crossOK 2 15 = true := by
  unfold crossOK
  exact crossFromMask cover15 (by rw [columnsEq15]; exact maskCheck2_15)

private theorem maskCheck2_16 : crossMaskOK (factorLists 2) (factorLists 16) columns16 = true := by decide +kernel
theorem cross2_16 : crossOK 2 16 = true := by
  unfold crossOK
  exact crossFromMask cover16 (by rw [columnsEq16]; exact maskCheck2_16)

private theorem maskCheck2_19 : crossMaskOK (factorLists 2) (factorLists 19) columns19 = true := by decide +kernel
theorem cross2_19 : crossOK 2 19 = true := by
  unfold crossOK
  exact crossFromMask cover19 (by rw [columnsEq19]; exact maskCheck2_19)

theorem crossChecks2 : ∀ j : Fin 21, separation 2 j = true → crossOK 2 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 2 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross2_1
  · intro h
    have hf : separation 2 2 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross2_3
  · intro h
    have hf : separation 2 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross2_5
  · intro h
    have hf : separation 2 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross2_7
  · exact fun _ => cross2_8
  · exact fun _ => cross2_9
  · intro h
    have hf : separation 2 10 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross2_11
  · exact fun _ => cross2_12
  · intro h
    have hf : separation 2 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross2_14
  · exact fun _ => cross2_15
  · exact fun _ => cross2_16
  · intro h
    have hf : separation 2 17 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 2 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross2_19
  · intro h
    have hf : separation 2 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks2
end FalsifaiC7.FactorKernel
