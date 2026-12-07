/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels13 : Vector (Vector Nat 7) 5 :=
  #v[#v[0, 0, 164032, 513, 282656, 8216, 68870],
    #v[2048, 0, 20, 172353, 333354, 16512, 0],
    #v[5169, 32960, 65548, 0, 0, 156418, 264192],
    #v[769, 0, 28676, 33842, 461000, 0, 0],
    #v[1, 0, 2, 12, 240, 3840, 520192]]
def columns13 : Vector (Vector Nat 7) 5 :=
  #v[#v[68870, 164032, 164545, 447201, 291385, 359742, 77086],
    #v[2048, 2068, 172373, 505727, 522219, 349866, 18560],
    #v[302321, 103677, 98508, 65548, 156418, 420610, 425779],
    #v[769, 29445, 62518, 523518, 494842, 461000, 769],
    #v[520193, 3, 14, 254, 4092, 524272, 524033]]
theorem columnsEq13 : columnsFromLabels sep7 labels13 = columns13 := by decide +kernel
private theorem check13_0 : checkRange sep7 (rowsOfCodes (factorLists 13)) labels13 0 19 (by decide) = true := by
  unfold checkRange
  rw [columnsEq13]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part13_0 : RangeOK sep7 (rowsOfCodes (factorLists 13)) labels13 0 19 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 13)) labels13 0 19 (by decide) check13_0
theorem cover13 : RangeOK sep7 (rowsOfCodes (factorLists 13)) labels13 0 (factorLists 13).length := part13_0
theorem independent13 : pairwiseOK (factorLists 13) = true :=
  independentFromRange (factorListsNodup 13) labels13 cover13
#print axioms columnsEq13
#print axioms cover13
#print axioms independent13
end FalsifaiC7.FactorKernel
