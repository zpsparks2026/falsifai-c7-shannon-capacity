import FalsifaiC7.FactorKernel.Factor0Range0
import FalsifaiC7.FactorKernel.Factor0Range1
import FalsifaiC7.FactorKernel.Factor0Range2
import FalsifaiC7.FactorKernel.Factor0Range3
import FalsifaiC7.FactorKernel.Factor0Range4
import FalsifaiC7.FactorKernel.Factor0Range5
import FalsifaiC7.FactorKernel.Factor0Range6
import FalsifaiC7.FactorKernel.Factor0Range7
import FalsifaiC7.FactorKernel.Factor0Range8
import FalsifaiC7.FactorKernel.Factor0Range9
import FalsifaiC7.FactorKernel.Factor0Range10
import FalsifaiC7.FactorKernel.Factor0Range11

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem join0_1 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 64 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 part0_0 part0_1
private theorem join0_2 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 96 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_1 part0_2
private theorem join0_3 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 128 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_2 part0_3
private theorem join0_4 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 160 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_3 part0_4
private theorem join0_5 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 192 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_4 part0_5
private theorem join0_6 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 224 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_5 part0_6
private theorem join0_7 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 256 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_6 part0_7
private theorem join0_8 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 288 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_7 part0_8
private theorem join0_9 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 320 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_8 part0_9
private theorem join0_10 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 352 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_9 part0_10
private theorem join0_11 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 359 :=
  joinRanges sep7 (rowsOfCodes (factorLists 0)) labels0 join0_10 part0_11
theorem cover0 : RangeOK sep7 (rowsOfCodes (factorLists 0)) labels0 0 (factorLists 0).length := join0_11
theorem independent0 : pairwiseOK (factorLists 0) = true :=
  independentFromRange (factorListsNodup 0) labels0 cover0
#print axioms columnsEq0
#print axioms cover0
#print axioms independent0
end FalsifaiC7.FactorKernel
