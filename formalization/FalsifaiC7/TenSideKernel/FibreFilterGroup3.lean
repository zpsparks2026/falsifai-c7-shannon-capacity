/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled integrated exchange candidate. -/
import FalsifaiC7.TenSideKernel.FibreDef

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

-- Avoid normalization of huge concrete sets by a style-only linter.
set_option linter.constructorNameAsVariable false

theorem fibreFilter_2_6846 : (tList 2).filter (wconf 6846) = [] := by
  decide +kernel

theorem fibreFilter_2_7525 : (tList 2).filter (wconf 7525) = [] := by
  decide +kernel

theorem fibreFilter_2_9681 : (tList 2).filter (wconf 9681) = [10079] := by
  decide +kernel

theorem fibreFilter_3_10219 : (tList 3).filter (wconf 10219) = [] := by
  decide +kernel

theorem fibreFilter_3_10429 : (tList 3).filter (wconf 10429) = [] := by
  decide +kernel

theorem fibreFilter_3_10845 : (tList 3).filter (wconf 10845) = [] := by
  decide +kernel

theorem fibreFilter_3_12277 : (tList 3).filter (wconf 12277) = [14328] := by
  decide +kernel

theorem fibreFilter_3_12844 : (tList 3).filter (wconf 12844) = [] := by
  decide +kernel

theorem fibreFilter_3_12864 : (tList 3).filter (wconf 12864) = [] := by
  decide +kernel

theorem fibreFilter_3_12888 : (tList 3).filter (wconf 12888) = [] := by
  decide +kernel

theorem fibreFilter_3_13158 : (tList 3).filter (wconf 13158) = [13108] := by
  decide +kernel

theorem fibreFilter_3_13358 : (tList 3).filter (wconf 13358) = [] := by
  decide +kernel

theorem fibreFilter_3_13364 : (tList 3).filter (wconf 13364) = [10913, 13069, 13666, 15708, 15136] := by
  decide +kernel

theorem fibreFilter_3_13425 : (tList 3).filter (wconf 13425) = [11373, 13761, 13069, 13368, 16175, 15490] := by
  decide +kernel

theorem fibreFilter_3_13677 : (tList 3).filter (wconf 13677) = [] := by
  decide +kernel

theorem fibreFilter_3_14733 : (tList 3).filter (wconf 14733) = [] := by
  decide +kernel

theorem fibreFilter_3_15643 : (tList 3).filter (wconf 15643) = [] := by
  decide +kernel

theorem fibreFilter_3_15685 : (tList 3).filter (wconf 15685) = [1321] := by
  decide +kernel

theorem fibreFilter_3_15822 : (tList 3).filter (wconf 15822) = [] := by
  decide +kernel

theorem fibreFilter_3_15910 : (tList 3).filter (wconf 15910) = [] := by
  decide +kernel

theorem fibreFilter_3_16046 : (tList 3).filter (wconf 16046) = [] := by
  decide +kernel

theorem fibreFilter_3_16125 : (tList 3).filter (wconf 16125) = [16175] := by
  decide +kernel

theorem fibreFilter_3_16204 : (tList 3).filter (wconf 16204) = [2177, 1749, 13404, 14194, 13761] := by
  decide +kernel

theorem fibreFilter_3_1825 : (tList 3).filter (wconf 1825) = [16175] := by
  decide +kernel

theorem fibreFilter_3_2182 : (tList 3).filter (wconf 2182) = [] := by
  decide +kernel

theorem fibreFilter_3_221 : (tList 3).filter (wconf 221) = [2671] := by
  decide +kernel

theorem fibreFilter_3_2385 : (tList 3).filter (wconf 2385) = [1749, 2041, 2722, 2671, 2685, 16400] := by
  decide +kernel

theorem fibreFilter_3_3810 : (tList 3).filter (wconf 3810) = [] := by
  decide +kernel

theorem fibreFilter_3_4092 : (tList 3).filter (wconf 4092) = [1684, 2041, 1356, 5848, 6450] := by
  decide +kernel

theorem fibreFilter_3_5408 : (tList 3).filter (wconf 5408) = [2671] := by
  decide +kernel

theorem fibreFilter_3_6093 : (tList 3).filter (wconf 6093) = [] := by
  decide +kernel

theorem fibreFilter_3_6110 : (tList 3).filter (wconf 6110) = [] := by
  decide +kernel

end FalsifaiC7.TenSide
