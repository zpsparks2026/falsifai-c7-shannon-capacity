import FalsifaiC7.FactorKernel.Factor7Range0
import FalsifaiC7.FactorKernel.Factor7Range1
import FalsifaiC7.FactorKernel.Factor7Range2
import FalsifaiC7.FactorKernel.Factor7Range3
import FalsifaiC7.FactorKernel.Factor7Range4
import FalsifaiC7.FactorKernel.Factor7Range5
import FalsifaiC7.FactorKernel.Factor7Range6
import FalsifaiC7.FactorKernel.Factor7Range7
import FalsifaiC7.FactorKernel.Factor7Range8
import FalsifaiC7.FactorKernel.Factor7Range9
import FalsifaiC7.FactorKernel.Factor7Range10

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem join7_1 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 64 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 part7_0 part7_1
private theorem join7_2 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 96 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 join7_1 part7_2
private theorem join7_3 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 128 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 join7_2 part7_3
private theorem join7_4 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 160 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 join7_3 part7_4
private theorem join7_5 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 192 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 join7_4 part7_5
private theorem join7_6 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 224 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 join7_5 part7_6
private theorem join7_7 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 256 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 join7_6 part7_7
private theorem join7_8 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 288 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 join7_7 part7_8
private theorem join7_9 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 320 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 join7_8 part7_9
private theorem join7_10 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 322 :=
  joinRanges sep7 (rowsOfCodes (factorLists 7)) labels7 join7_9 part7_10
theorem cover7 : RangeOK sep7 (rowsOfCodes (factorLists 7)) labels7 0 (factorLists 7).length := join7_10
theorem independent7 : pairwiseOK (factorLists 7) = true :=
  independentFromRange (factorListsNodup 7) labels7 cover7
#print axioms columnsEq7
#print axioms cover7
#print axioms independent7
end FalsifaiC7.FactorKernel
