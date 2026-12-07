/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor3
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

private theorem maskCheck17_1 : crossMaskOK (factorLists 17) (factorLists 1) columns1 = true := by decide +kernel
theorem cross17_1 : crossOK 17 1 = true := by
  unfold crossOK
  exact crossFromMask cover1 (by rw [columnsEq1]; exact maskCheck17_1)

private theorem maskCheck17_3 : crossMaskOK (factorLists 17) (factorLists 3) columns3 = true := by decide +kernel
theorem cross17_3 : crossOK 17 3 = true := by
  unfold crossOK
  exact crossFromMask cover3 (by rw [columnsEq3]; exact maskCheck17_3)

private theorem maskCheck17_12 : crossMaskOK (factorLists 17) (factorLists 12) columns12 = true := by decide +kernel
theorem cross17_12 : crossOK 17 12 = true := by
  unfold crossOK
  exact crossFromMask cover12 (by rw [columnsEq12]; exact maskCheck17_12)

private theorem maskCheck17_14 : crossMaskOK (factorLists 17) (factorLists 14) columns14 = true := by decide +kernel
theorem cross17_14 : crossOK 17 14 = true := by
  unfold crossOK
  exact crossFromMask cover14 (by rw [columnsEq14]; exact maskCheck17_14)

private theorem maskCheck17_15 : crossMaskOK (factorLists 17) (factorLists 15) columns15 = true := by decide +kernel
theorem cross17_15 : crossOK 17 15 = true := by
  unfold crossOK
  exact crossFromMask cover15 (by rw [columnsEq15]; exact maskCheck17_15)

private theorem maskCheck17_16 : crossMaskOK (factorLists 17) (factorLists 16) columns16 = true := by decide +kernel
theorem cross17_16 : crossOK 17 16 = true := by
  unfold crossOK
  exact crossFromMask cover16 (by rw [columnsEq16]; exact maskCheck17_16)

private theorem maskCheck17_19 : crossMaskOK (factorLists 17) (factorLists 19) columns19 = true := by decide +kernel
theorem cross17_19 : crossOK 17 19 = true := by
  unfold crossOK
  exact crossFromMask cover19 (by rw [columnsEq19]; exact maskCheck17_19)

theorem crossChecks17 : ∀ j : Fin 21, separation 17 j = true → crossOK 17 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 17 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross17_1
  · intro h
    have hf : separation 17 2 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross17_3
  · intro h
    have hf : separation 17 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 17 5 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 17 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 17 7 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 17 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 17 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 17 10 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 17 11 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross17_12
  · intro h
    have hf : separation 17 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross17_14
  · exact fun _ => cross17_15
  · exact fun _ => cross17_16
  · intro h
    have hf : separation 17 17 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 17 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross17_19
  · intro h
    have hf : separation 17 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks17
end FalsifaiC7.FactorKernel
