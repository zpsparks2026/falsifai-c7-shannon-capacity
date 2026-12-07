import FalsifaiC7.FactorKernel.Factor0Data

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem check0_11 : checkRange sep7 (rowsOfCodes (factorLists 0)) labels0 352 7 (by decide) = true := by
  unfold checkRange
  rw [columnsEq0]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
theorem part0_11 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 352 359 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 0)) labels0 352 7 (by decide) check0_11
#print axioms part0_11
end FalsifaiC7.FactorKernel
