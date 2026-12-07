/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels6 : Vector (Vector Nat 7) 5 :=
  #v[#v[0, 0, 128, 8, 32, 2, 85],
    #v[16, 0, 0, 134, 105, 0, 0],
    #v[8, 2, 64, 0, 0, 133, 48],
    #v[4, 32, 0, 11, 208, 0, 0],
    #v[0, 0, 1, 0, 2, 28, 224]]
def columns6 : Vector (Vector Nat 7) 5 :=
  #v[#v[85, 128, 136, 168, 42, 119, 87],
    #v[16, 16, 134, 239, 239, 105, 16],
    #v[58, 74, 66, 64, 133, 181, 189],
    #v[36, 36, 43, 219, 219, 208, 4],
    #v[224, 1, 1, 3, 30, 254, 252]]
theorem columnsEq6 : columnsFromLabels sep7 labels6 = columns6 := by decide +kernel
private theorem check6_0 : checkRange sep7 (rowsOfCodes (factorLists 6)) labels6 0 8 (by decide) = true := by
  unfold checkRange
  rw [columnsEq6]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part6_0 : RangeOK sep7 (rowsOfCodes (factorLists 6)) labels6 0 8 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 6)) labels6 0 8 (by decide) check6_0
theorem cover6 : RangeOK sep7 (rowsOfCodes (factorLists 6)) labels6 0 (factorLists 6).length := part6_0
theorem independent6 : pairwiseOK (factorLists 6) = true :=
  independentFromRange (factorListsNodup 6) labels6 cover6
#print axioms columnsEq6
#print axioms cover6
#print axioms independent6
end FalsifaiC7.FactorKernel
