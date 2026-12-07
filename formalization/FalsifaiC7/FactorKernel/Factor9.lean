import FalsifaiC7.FactorKernel.Factor9Range0
import FalsifaiC7.FactorKernel.Factor9Range1
import FalsifaiC7.FactorKernel.Factor9Range2
import FalsifaiC7.FactorKernel.Factor9Range3
import FalsifaiC7.FactorKernel.Factor9Range4
import FalsifaiC7.FactorKernel.Factor9Range5
import FalsifaiC7.FactorKernel.Factor9Range6
import FalsifaiC7.FactorKernel.Factor9Range7
import FalsifaiC7.FactorKernel.Factor9Range8
import FalsifaiC7.FactorKernel.Factor9Range9
import FalsifaiC7.FactorKernel.Factor9Range10

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem join9_1 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 64 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 part9_0 part9_1
private theorem join9_2 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 96 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 join9_1 part9_2
private theorem join9_3 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 128 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 join9_2 part9_3
private theorem join9_4 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 160 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 join9_3 part9_4
private theorem join9_5 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 192 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 join9_4 part9_5
private theorem join9_6 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 224 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 join9_5 part9_6
private theorem join9_7 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 256 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 join9_6 part9_7
private theorem join9_8 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 288 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 join9_7 part9_8
private theorem join9_9 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 320 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 join9_8 part9_9
private theorem join9_10 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 323 :=
  joinRanges sep7 (rowsOfCodes (factorLists 9)) labels9 join9_9 part9_10
theorem cover9 : RangeOK sep7 (rowsOfCodes (factorLists 9)) labels9 0 (factorLists 9).length := join9_10
theorem independent9 : pairwiseOK (factorLists 9) = true :=
  independentFromRange (factorListsNodup 9) labels9 cover9
#print axioms columnsEq9
#print axioms cover9
#print axioms independent9
end FalsifaiC7.FactorKernel
