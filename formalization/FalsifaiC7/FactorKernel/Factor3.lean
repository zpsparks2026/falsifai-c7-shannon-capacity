/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels3 : Vector (Vector Nat 7) 5 :=
  #v[#v[33964548, 6326272, 65538, 0, 0, 26228128, 524377],
    #v[34603008, 0, 17043458, 12738628, 2689072, 33161, 1536],
    #v[33554432, 0, 448, 73730, 10618892, 1065985, 21795376],
    #v[6293504, 0, 8705, 49346, 25232412, 921856, 34603040],
    #v[63, 448, 1536, 0, 6144, 2088960, 65011712]]
def columns3 : Vector (Vector Nat 7) 5 :=
  #v[#v[40815197, 40356358, 6391810, 65538, 26228128, 26752505, 60717053],
    #v[34604544, 51646466, 29782086, 32471158, 15460861, 2723769, 34637705],
    #v[55349808, 33554880, 74178, 10693070, 11758607, 33480253, 56415793],
    #v[40896544, 6302209, 58051, 25290463, 26203614, 60757308, 41818400],
    #v[65012223, 2047, 1984, 7680, 2095104, 67106816, 67100735]]
theorem columnsEq3 : columnsFromLabels sep7 labels3 = columns3 := by decide +kernel
private theorem check3_0 : checkRange sep7 (rowsOfCodes (factorLists 3)) labels3 0 26 (by decide) = true := by
  unfold checkRange
  rw [columnsEq3]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part3_0 : RangeOK sep7 (rowsOfCodes (factorLists 3)) labels3 0 26 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 3)) labels3 0 26 (by decide) check3_0
theorem cover3 : RangeOK sep7 (rowsOfCodes (factorLists 3)) labels3 0 (factorLists 3).length := part3_0
theorem independent3 : pairwiseOK (factorLists 3) = true :=
  independentFromRange (factorListsNodup 3) labels3 cover3
#print axioms columnsEq3
#print axioms cover3
#print axioms independent3
end FalsifaiC7.FactorKernel
