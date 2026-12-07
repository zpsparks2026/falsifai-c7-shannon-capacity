import FalsifaiC7.FactorKernel.Factor10Range0
import FalsifaiC7.FactorKernel.Factor10Range1
import FalsifaiC7.FactorKernel.Factor10Range2
import FalsifaiC7.FactorKernel.Factor10Range3
import FalsifaiC7.FactorKernel.Factor10Range4
import FalsifaiC7.FactorKernel.Factor10Range5
import FalsifaiC7.FactorKernel.Factor10Range6
import FalsifaiC7.FactorKernel.Factor10Range7
import FalsifaiC7.FactorKernel.Factor10Range8
import FalsifaiC7.FactorKernel.Factor10Range9
import FalsifaiC7.FactorKernel.Factor10Range10

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem join10_1 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 64 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 part10_0 part10_1
private theorem join10_2 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 96 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 join10_1 part10_2
private theorem join10_3 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 128 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 join10_2 part10_3
private theorem join10_4 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 160 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 join10_3 part10_4
private theorem join10_5 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 192 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 join10_4 part10_5
private theorem join10_6 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 224 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 join10_5 part10_6
private theorem join10_7 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 256 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 join10_6 part10_7
private theorem join10_8 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 288 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 join10_7 part10_8
private theorem join10_9 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 320 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 join10_8 part10_9
private theorem join10_10 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 322 :=
  joinRanges sep7 (rowsOfCodes (factorLists 10)) labels10 join10_9 part10_10
theorem cover10 : RangeOK sep7 (rowsOfCodes (factorLists 10)) labels10 0 (factorLists 10).length := join10_10
theorem independent10 : pairwiseOK (factorLists 10) = true :=
  independentFromRange (factorListsNodup 10) labels10 cover10
#print axioms columnsEq10
#print axioms cover10
#print axioms independent10
end FalsifaiC7.FactorKernel
