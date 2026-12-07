import FalsifaiC7.FactorKernel.Factor12Data

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem check12_10 : checkRange sep7 (rowsOfCodes (factorLists 12)) labels12 320 3 (by decide) = true := by
  unfold checkRange
  rw [columnsEq12]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
theorem part12_10 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 320 323 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 12)) labels12 320 3 (by decide) check12_10
#print axioms part12_10
end FalsifaiC7.FactorKernel
