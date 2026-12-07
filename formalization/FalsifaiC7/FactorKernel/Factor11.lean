import FalsifaiC7.FactorKernel.Factor11Range0
import FalsifaiC7.FactorKernel.Factor11Range1
import FalsifaiC7.FactorKernel.Factor11Range2
import FalsifaiC7.FactorKernel.Factor11Range3
import FalsifaiC7.FactorKernel.Factor11Range4
import FalsifaiC7.FactorKernel.Factor11Range5
import FalsifaiC7.FactorKernel.Factor11Range6
import FalsifaiC7.FactorKernel.Factor11Range7
import FalsifaiC7.FactorKernel.Factor11Range8
import FalsifaiC7.FactorKernel.Factor11Range9
import FalsifaiC7.FactorKernel.Factor11Range10

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem join11_1 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 64 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 part11_0 part11_1
private theorem join11_2 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 96 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 join11_1 part11_2
private theorem join11_3 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 128 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 join11_2 part11_3
private theorem join11_4 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 160 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 join11_3 part11_4
private theorem join11_5 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 192 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 join11_4 part11_5
private theorem join11_6 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 224 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 join11_5 part11_6
private theorem join11_7 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 256 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 join11_6 part11_7
private theorem join11_8 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 288 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 join11_7 part11_8
private theorem join11_9 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 320 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 join11_8 part11_9
private theorem join11_10 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 322 :=
  joinRanges sep7 (rowsOfCodes (factorLists 11)) labels11 join11_9 part11_10
theorem cover11 : RangeOK sep7 (rowsOfCodes (factorLists 11)) labels11 0 (factorLists 11).length := join11_10
theorem independent11 : pairwiseOK (factorLists 11) = true :=
  independentFromRange (factorListsNodup 11) labels11 cover11
#print axioms columnsEq11
#print axioms cover11
#print axioms independent11
end FalsifaiC7.FactorKernel
