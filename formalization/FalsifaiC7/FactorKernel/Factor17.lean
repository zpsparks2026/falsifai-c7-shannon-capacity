/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels17 : Vector (Vector Nat 7) 5 :=
  #v[#v[0, 0, 33152, 66049, 151616, 8232, 265238],
    #v[0, 0, 65572, 41105, 398922, 16640, 2048],
    #v[7265, 295296, 12, 0, 0, 90642, 131072],
    #v[513, 16, 28676, 33890, 199048, 262144, 0],
    #v[1, 0, 2, 12, 496, 3584, 520192]]
def columns17 : Vector (Vector Nat 7) 5 :=
  #v[#v[265238, 33152, 99201, 250817, 225897, 425086, 273470],
    #v[2048, 65572, 106677, 505599, 456667, 417610, 18688],
    #v[433633, 302573, 295308, 12, 90642, 221714, 228979],
    #v[529, 29205, 62582, 261614, 495082, 461192, 262657],
    #v[520193, 3, 14, 510, 4092, 524272, 523777]]
theorem columnsEq17 : columnsFromLabels sep7 labels17 = columns17 := by decide +kernel
private theorem check17_0 : checkRange sep7 (rowsOfCodes (factorLists 17)) labels17 0 19 (by decide) = true := by
  unfold checkRange
  rw [columnsEq17]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part17_0 : RangeOK sep7 (rowsOfCodes (factorLists 17)) labels17 0 19 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 17)) labels17 0 19 (by decide) check17_0
theorem cover17 : RangeOK sep7 (rowsOfCodes (factorLists 17)) labels17 0 (factorLists 17).length := part17_0
theorem independent17 : pairwiseOK (factorLists 17) = true :=
  independentFromRange (factorListsNodup 17) labels17 cover17
#print axioms columnsEq17
#print axioms cover17
#print axioms independent17
end FalsifaiC7.FactorKernel
