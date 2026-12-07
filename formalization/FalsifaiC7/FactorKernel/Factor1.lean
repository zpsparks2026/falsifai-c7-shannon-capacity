import FalsifaiC7.FactorKernel.Factor1Range0
import FalsifaiC7.FactorKernel.Factor1Range1
import FalsifaiC7.FactorKernel.Factor1Range2
import FalsifaiC7.FactorKernel.Factor1Range3
import FalsifaiC7.FactorKernel.Factor1Range4
import FalsifaiC7.FactorKernel.Factor1Range5
import FalsifaiC7.FactorKernel.Factor1Range6
import FalsifaiC7.FactorKernel.Factor1Range7
import FalsifaiC7.FactorKernel.Factor1Range8
import FalsifaiC7.FactorKernel.Factor1Range9
import FalsifaiC7.FactorKernel.Factor1Range10

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem join1_1 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 64 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 part1_0 part1_1
private theorem join1_2 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 96 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 join1_1 part1_2
private theorem join1_3 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 128 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 join1_2 part1_3
private theorem join1_4 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 160 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 join1_3 part1_4
private theorem join1_5 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 192 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 join1_4 part1_5
private theorem join1_6 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 224 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 join1_5 part1_6
private theorem join1_7 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 256 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 join1_6 part1_7
private theorem join1_8 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 288 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 join1_7 part1_8
private theorem join1_9 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 320 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 join1_8 part1_9
private theorem join1_10 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 322 :=
  joinRanges sep7 (rowsOfCodes (factorLists 1)) labels1 join1_9 part1_10
theorem cover1 : RangeOK sep7 (rowsOfCodes (factorLists 1)) labels1 0 (factorLists 1).length := join1_10
theorem independent1 : pairwiseOK (factorLists 1) = true :=
  independentFromRange (factorListsNodup 1) labels1 cover1
#print axioms columnsEq1
#print axioms cover1
#print axioms independent1
end FalsifaiC7.FactorKernel
