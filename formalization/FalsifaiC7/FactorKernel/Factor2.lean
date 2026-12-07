/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels2 : Vector (Vector Nat 7) 5 :=
  #v[#v[4, 0, 33152, 66049, 151616, 8232, 265234],
    #v[0, 0, 65570, 41105, 398924, 16640, 2048],
    #v[7265, 295296, 10, 0, 0, 90644, 131072],
    #v[513, 16, 28674, 33892, 199048, 262144, 0],
    #v[1, 0, 0, 14, 496, 3584, 520192]]
def columns2 : Vector (Vector Nat 7) 5 :=
  #v[#v[265238, 33156, 99201, 250817, 225897, 425082, 273470],
    #v[2048, 65570, 106675, 505599, 456669, 417612, 18688],
    #v[433633, 302571, 295306, 10, 90644, 221716, 228981],
    #v[529, 29203, 62582, 261614, 495084, 461192, 262657],
    #v[520193, 1, 14, 510, 4094, 524272, 523777]]
theorem columnsEq2 : columnsFromLabels sep7 labels2 = columns2 := by decide +kernel
private theorem check2_0 : checkRange sep7 (rowsOfCodes (factorLists 2)) labels2 0 19 (by decide) = true := by
  unfold checkRange
  rw [columnsEq2]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part2_0 : RangeOK sep7 (rowsOfCodes (factorLists 2)) labels2 0 19 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 2)) labels2 0 19 (by decide) check2_0
theorem cover2 : RangeOK sep7 (rowsOfCodes (factorLists 2)) labels2 0 (factorLists 2).length := part2_0
theorem independent2 : pairwiseOK (factorLists 2) = true :=
  independentFromRange (factorListsNodup 2) labels2 cover2
#print axioms columnsEq2
#print axioms cover2
#print axioms independent2
end FalsifaiC7.FactorKernel
