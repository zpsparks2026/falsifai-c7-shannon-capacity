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

theorem fibreFilter_1_7525 : (tList 1).filter (wconf 7525) = [7189, 9632] := by
  decide +kernel

theorem fibreFilter_1_9681 : (tList 1).filter (wconf 9681) = [9632] := by
  decide +kernel

theorem fibreFilter_2_10219 : (tList 2).filter (wconf 10219) = [7511, 7481, 10556, 10512, 13011] := by
  decide +kernel

theorem fibreFilter_2_10429 : (tList 2).filter (wconf 10429) = [10079] := by
  decide +kernel

theorem fibreFilter_2_10845 : (tList 2).filter (wconf 10845) = [] := by
  decide +kernel

theorem fibreFilter_2_12277 : (tList 2).filter (wconf 12277) = [] := by
  decide +kernel

theorem fibreFilter_2_12844 : (tList 2).filter (wconf 12844) = [] := by
  decide +kernel

theorem fibreFilter_2_12864 : (tList 2).filter (wconf 12864) = [10512, 10079, 10077, 15307, 14874, 15664] := by
  decide +kernel

theorem fibreFilter_2_12888 : (tList 2).filter (wconf 12888) = [] := by
  decide +kernel

theorem fibreFilter_2_13158 : (tList 2).filter (wconf 13158) = [] := by
  decide +kernel

theorem fibreFilter_2_13358 : (tList 2).filter (wconf 13358) = [13016] := by
  decide +kernel

theorem fibreFilter_2_13364 : (tList 2).filter (wconf 13364) = [] := by
  decide +kernel

theorem fibreFilter_2_13425 : (tList 2).filter (wconf 13425) = [] := by
  decide +kernel

theorem fibreFilter_2_13677 : (tList 2).filter (wconf 13677) = [11283] := by
  decide +kernel

theorem fibreFilter_2_14733 : (tList 2).filter (wconf 14733) = [15083] := by
  decide +kernel

theorem fibreFilter_2_15643 : (tList 2).filter (wconf 15643) = [839, 13529, 15307, 16043, 15992] := by
  decide +kernel

theorem fibreFilter_2_15685 : (tList 2).filter (wconf 15685) = [] := by
  decide +kernel

theorem fibreFilter_2_15822 : (tList 2).filter (wconf 15822) = [] := by
  decide +kernel

theorem fibreFilter_2_15910 : (tList 2).filter (wconf 15910) = [15953] := by
  decide +kernel

theorem fibreFilter_2_16046 : (tList 2).filter (wconf 16046) = [] := by
  decide +kernel

theorem fibreFilter_2_16125 : (tList 2).filter (wconf 16125) = [] := by
  decide +kernel

theorem fibreFilter_2_16204 : (tList 2).filter (wconf 16204) = [] := by
  decide +kernel

theorem fibreFilter_2_1825 : (tList 2).filter (wconf 1825) = [] := by
  decide +kernel

theorem fibreFilter_2_2182 : (tList 2).filter (wconf 2182) = [] := by
  decide +kernel

theorem fibreFilter_2_221 : (tList 2).filter (wconf 221) = [] := by
  decide +kernel

theorem fibreFilter_2_2385 : (tList 2).filter (wconf 2385) = [] := by
  decide +kernel

theorem fibreFilter_2_3810 : (tList 2).filter (wconf 3810) = [] := by
  decide +kernel

theorem fibreFilter_2_4092 : (tList 2).filter (wconf 4092) = [] := by
  decide +kernel

theorem fibreFilter_2_5408 : (tList 2).filter (wconf 5408) = [] := by
  decide +kernel

theorem fibreFilter_2_6093 : (tList 2).filter (wconf 6093) = [] := by
  decide +kernel

theorem fibreFilter_2_6110 : (tList 2).filter (wconf 6110) = [] := by
  decide +kernel

theorem fibreFilter_2_6494 : (tList 2).filter (wconf 6494) = [8601] := by
  decide +kernel

end FalsifaiC7.TenSide
