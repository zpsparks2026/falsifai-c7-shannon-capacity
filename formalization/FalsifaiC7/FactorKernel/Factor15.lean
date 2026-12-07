/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.FactorData
import FalsifaiC7.FactorReflection

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def labels15 : Vector (Vector Nat 7) 5 :=
  #v[#v[33759492, 3163136, 32770, 0, 0, 29891264, 262201],
    #v[34078720, 0, 16910338, 10563620, 5538832, 16585, 768],
    #v[33554432, 0, 4320, 32770, 9503756, 532993, 23480592],
    #v[7341056, 0, 257, 28770, 25199132, 460928, 34078720],
    #v[31, 224, 768, 0, 3072, 1044480, 66060288]]
def columns15 : Vector (Vector Nat 7) 5 :=
  #v[#v[37184829, 36955398, 3195906, 32770, 29891264, 30153465, 63912957],
    #v[34079488, 50989058, 27473958, 33012790, 16119037, 5556185, 34096073],
    #v[57035024, 33558752, 37090, 9540846, 10069519, 33517341, 57568017],
    #v[41419776, 7341313, 29027, 25228159, 25688830, 59738780, 41880704],
    #v[66060543, 1023, 992, 3840, 1047552, 67107840, 67104799]]
theorem columnsEq15 : columnsFromLabels sep7 labels15 = columns15 := by decide +kernel
private theorem check15_0 : checkRange sep7 (rowsOfCodes (factorLists 15)) labels15 0 26 (by decide) = true := by
  unfold checkRange
  rw [columnsEq15]
  apply List.all_eq_true.mpr
  intro t ht
  clear ht
  fin_cases t <;>
    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>
    constructor <;> decide +kernel
private theorem part15_0 : RangeOK sep7 (rowsOfCodes (factorLists 15)) labels15 0 26 :=
  checkRange_sound sep7 (rowsOfCodes (factorLists 15)) labels15 0 26 (by decide) check15_0
theorem cover15 : RangeOK sep7 (rowsOfCodes (factorLists 15)) labels15 0 (factorLists 15).length := part15_0
theorem independent15 : pairwiseOK (factorLists 15) = true :=
  independentFromRange (factorListsNodup 15) labels15 cover15
#print axioms columnsEq15
#print axioms cover15
#print axioms independent15
end FalsifaiC7.FactorKernel
