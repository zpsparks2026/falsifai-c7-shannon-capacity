/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels18 : Vector (Vector Nat 7) 5 :=
  #v[#v[4, 0, 32960, 66049, 151584, 8216, 265474],
    #v[0, 0, 65554, 41281, 398892, 16512, 2048],
    #v[7217, 295104, 10, 0, 0, 90884, 131072],
    #v[769, 0, 28674, 33844, 198856, 262144, 0],
    #v[1, 0, 0, 14, 240, 3840, 520192]]
def columns18 : Vector (Vector Nat 7) 5 :=
  #v[#v[265478, 32964, 99009, 250593, 225849, 425274, 273694],
    #v[2048, 65554, 106835, 505727, 456685, 417452, 18560],
    #v[433393, 302331, 295114, 10, 90884, 221956, 229173],
    #v[769, 29443, 62518, 261374, 494844, 461000, 262913],
    #v[520193, 1, 14, 254, 4094, 524272, 524033]]
theorem columnsEq18 : columnsFromLabels sep7 labels18 = columns18 := by decide +kernel
private theorem check18_0 : checkRange sep7 (rowsOfCodes (factorLists 18)) labels18 0 19 (by decide) = true := by
  unfold checkRange
  rw [columnsEq18]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part18_0 : RangeOK sep7 (rowsOfCodes (factorLists 18)) labels18 0 19 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 18)) labels18 0 19 (by decide) check18_0
theorem cover18 : RangeOK sep7 (rowsOfCodes (factorLists 18)) labels18 0 (factorLists 18).length := part18_0
theorem independent18 : pairwiseOK (factorLists 18) = true :=
  independentFromRange (factorListsNodup 18) labels18 cover18
#print axioms columnsEq18
#print axioms cover18
#print axioms independent18
end FalsifaiC7.FactorKernel
