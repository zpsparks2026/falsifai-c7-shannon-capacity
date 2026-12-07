import FalsifaiC7.FactorKernel.Factor12Range0
import FalsifaiC7.FactorKernel.Factor12Range1
import FalsifaiC7.FactorKernel.Factor12Range2
import FalsifaiC7.FactorKernel.Factor12Range3
import FalsifaiC7.FactorKernel.Factor12Range4
import FalsifaiC7.FactorKernel.Factor12Range5
import FalsifaiC7.FactorKernel.Factor12Range6
import FalsifaiC7.FactorKernel.Factor12Range7
import FalsifaiC7.FactorKernel.Factor12Range8
import FalsifaiC7.FactorKernel.Factor12Range9
import FalsifaiC7.FactorKernel.Factor12Range10

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem join12_1 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 64 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 part12_0 part12_1
private theorem join12_2 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 96 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 join12_1 part12_2
private theorem join12_3 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 128 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 join12_2 part12_3
private theorem join12_4 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 160 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 join12_3 part12_4
private theorem join12_5 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 192 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 join12_4 part12_5
private theorem join12_6 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 224 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 join12_5 part12_6
private theorem join12_7 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 256 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 join12_6 part12_7
private theorem join12_8 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 288 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 join12_7 part12_8
private theorem join12_9 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 320 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 join12_8 part12_9
private theorem join12_10 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 323 :=
  joinRanges sep7 (rowsOfCodes (factorLists 12)) labels12 join12_9 part12_10
theorem cover12 : RangeOK sep7 (rowsOfCodes (factorLists 12)) labels12 0 (factorLists 12).length := join12_10
theorem independent12 : pairwiseOK (factorLists 12) = true :=
  independentFromRange (factorListsNodup 12) labels12 cover12
#print axioms columnsEq12
#print axioms cover12
#print axioms independent12
end FalsifaiC7.FactorKernel
