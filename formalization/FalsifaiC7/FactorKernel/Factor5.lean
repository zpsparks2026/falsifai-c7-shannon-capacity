/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels5 : Vector (Vector Nat 7) 5 :=
  #v[#v[32, 128, 8, 0, 0, 68, 19],
    #v[0, 16, 0, 164, 73, 2, 0],
    #v[0, 0, 4, 1, 128, 34, 88],
    #v[64, 0, 0, 14, 129, 16, 32],
    #v[1, 2, 0, 0, 0, 60, 192]]
def columns5 : Vector (Vector Nat 7) 5 :=
  #v[#v[179, 168, 136, 8, 68, 87, 119],
    #v[16, 16, 180, 237, 239, 75, 2],
    #v[88, 4, 5, 133, 163, 250, 122],
    #v[96, 64, 14, 143, 159, 177, 112],
    #v[195, 3, 2, 0, 60, 252, 253]]
theorem columnsEq5 : columnsFromLabels sep7 labels5 = columns5 := by decide +kernel
private theorem check5_0 : checkRange sep7 (rowsOfCodes (factorLists 5)) labels5 0 8 (by decide) = true := by
  unfold checkRange
  rw [columnsEq5]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part5_0 : RangeOK sep7 (rowsOfCodes (factorLists 5)) labels5 0 8 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 5)) labels5 0 8 (by decide) check5_0
theorem cover5 : RangeOK sep7 (rowsOfCodes (factorLists 5)) labels5 0 (factorLists 5).length := part5_0
theorem independent5 : pairwiseOK (factorLists 5) = true :=
  independentFromRange (factorListsNodup 5) labels5 cover5
#print axioms columnsEq5
#print axioms cover5
#print axioms independent5
end FalsifaiC7.FactorKernel
