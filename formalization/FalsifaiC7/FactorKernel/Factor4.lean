/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels4 : Vector (Vector Nat 7) 5 :=
  #v[#v[32, 1, 0, 2, 8, 4, 208],
    #v[16, 0, 0, 37, 202, 0, 0],
    #v[2, 4, 0, 64, 1, 160, 24],
    #v[0, 8, 0, 134, 81, 0, 32],
    #v[64, 0, 128, 0, 4, 50, 9]]
def columns4 : Vector (Vector Nat 7) 5 :=
  #v[#v[241, 33, 3, 10, 14, 220, 244],
    #v[16, 16, 37, 239, 239, 202, 16],
    #v[30, 6, 68, 65, 225, 185, 186],
    #v[40, 8, 142, 215, 215, 113, 32],
    #v[73, 192, 128, 132, 54, 63, 123]]
theorem columnsEq4 : columnsFromLabels sep7 labels4 = columns4 := by decide +kernel
private theorem check4_0 : checkRange sep7 (rowsOfCodes (factorLists 4)) labels4 0 8 (by decide) = true := by
  unfold checkRange
  rw [columnsEq4]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part4_0 : RangeOK sep7 (rowsOfCodes (factorLists 4)) labels4 0 8 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 4)) labels4 0 8 (by decide) check4_0
theorem cover4 : RangeOK sep7 (rowsOfCodes (factorLists 4)) labels4 0 (factorLists 4).length := part4_0
theorem independent4 : pairwiseOK (factorLists 4) = true :=
  independentFromRange (factorListsNodup 4) labels4 cover4
#print axioms columnsEq4
#print axioms cover4
#print axioms independent4
end FalsifaiC7.FactorKernel
