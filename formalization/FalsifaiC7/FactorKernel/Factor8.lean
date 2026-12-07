import FalsifaiC7.FactorKernel.Factor8Range0
import FalsifaiC7.FactorKernel.Factor8Range1
import FalsifaiC7.FactorKernel.Factor8Range2
import FalsifaiC7.FactorKernel.Factor8Range3
import FalsifaiC7.FactorKernel.Factor8Range4
import FalsifaiC7.FactorKernel.Factor8Range5
import FalsifaiC7.FactorKernel.Factor8Range6
import FalsifaiC7.FactorKernel.Factor8Range7
import FalsifaiC7.FactorKernel.Factor8Range8
import FalsifaiC7.FactorKernel.Factor8Range9
import FalsifaiC7.FactorKernel.Factor8Range10

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem join8_1 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 64 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 part8_0 part8_1
private theorem join8_2 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 96 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 join8_1 part8_2
private theorem join8_3 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 128 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 join8_2 part8_3
private theorem join8_4 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 160 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 join8_3 part8_4
private theorem join8_5 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 192 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 join8_4 part8_5
private theorem join8_6 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 224 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 join8_5 part8_6
private theorem join8_7 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 256 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 join8_6 part8_7
private theorem join8_8 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 288 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 join8_7 part8_8
private theorem join8_9 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 320 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 join8_8 part8_9
private theorem join8_10 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 323 :=
  joinRanges sep7 (rowsOfCodes (factorLists 8)) labels8 join8_9 part8_10
theorem cover8 : RangeOK sep7 (rowsOfCodes (factorLists 8)) labels8 0 (factorLists 8).length := join8_10
theorem independent8 : pairwiseOK (factorLists 8) = true :=
  independentFromRange (factorListsNodup 8) labels8 cover8
#print axioms columnsEq8
#print axioms cover8
#print axioms independent8
end FalsifaiC7.FactorKernel
