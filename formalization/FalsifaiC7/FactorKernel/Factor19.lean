/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels19 : Vector (Vector Nat 7) 5 :=
  #v[#v[33964548, 6293504, 98306, 0, 0, 26228128, 524377],
    #v[34603008, 0, 17043458, 12738628, 2721840, 393, 1536],
    #v[33554432, 0, 8640, 65538, 10618892, 1065985, 21795376],
    #v[6293504, 0, 513, 57538, 25232412, 921856, 34603040],
    #v[63, 448, 1536, 0, 6144, 2088960, 65011712]]
def columns19 : Vector (Vector Nat 7) 5 :=
  #v[#v[40782429, 40356358, 6391810, 98306, 26228128, 26752505, 60717053],
    #v[34604544, 51646466, 29782086, 32503926, 15460861, 2723769, 34604937],
    #v[55349808, 33563072, 74178, 10693070, 11750415, 33480253, 56415793],
    #v[40896544, 6294017, 58051, 25290463, 26211806, 60757308, 41818400],
    #v[65012223, 2047, 1984, 7680, 2095104, 67106816, 67100735]]
theorem columnsEq19 : columnsFromLabels sep7 labels19 = columns19 := by decide +kernel
private theorem check19_0 : checkRange sep7 (rowsOfCodes (factorLists 19)) labels19 0 26 (by decide) = true := by
  unfold checkRange
  rw [columnsEq19]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part19_0 : RangeOK sep7 (rowsOfCodes (factorLists 19)) labels19 0 26 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 19)) labels19 0 26 (by decide) check19_0
theorem cover19 : RangeOK sep7 (rowsOfCodes (factorLists 19)) labels19 0 (factorLists 19).length := part19_0
theorem independent19 : pairwiseOK (factorLists 19) = true :=
  independentFromRange (factorListsNodup 19) labels19 cover19
#print axioms columnsEq19
#print axioms cover19
#print axioms independent19
end FalsifaiC7.FactorKernel
