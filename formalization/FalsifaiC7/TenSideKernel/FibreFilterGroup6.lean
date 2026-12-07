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

theorem fibreFilter_5_6093 : (tList 5).filter (wconf 6093) = [4092] := by
  decide +kernel

theorem fibreFilter_5_6110 : (tList 5).filter (wconf 6110) = [] := by
  decide +kernel

theorem fibreFilter_5_6494 : (tList 5).filter (wconf 6494) = [4092] := by
  decide +kernel

theorem fibreFilter_5_6846 : (tList 5).filter (wconf 6846) = [] := by
  decide +kernel

theorem fibreFilter_5_7525 : (tList 5).filter (wconf 7525) = [] := by
  decide +kernel

theorem fibreFilter_5_9681 : (tList 5).filter (wconf 9681) = [] := by
  decide +kernel

theorem fibreFilter_6_10219 : (tList 6).filter (wconf 10219) = [10219] := by
  decide +kernel

theorem fibreFilter_6_10429 : (tList 6).filter (wconf 10429) = [] := by
  decide +kernel

theorem fibreFilter_6_10845 : (tList 6).filter (wconf 10845) = [] := by
  decide +kernel

theorem fibreFilter_6_12277 : (tList 6).filter (wconf 12277) = [10219, 14733] := by
  decide +kernel

theorem fibreFilter_6_12844 : (tList 6).filter (wconf 12844) = [15643] := by
  decide +kernel

theorem fibreFilter_6_12864 : (tList 6).filter (wconf 12864) = [12864] := by
  decide +kernel

theorem fibreFilter_6_12888 : (tList 6).filter (wconf 12888) = [] := by
  decide +kernel

theorem fibreFilter_6_13158 : (tList 6).filter (wconf 13158) = [12864, 15910] := by
  decide +kernel

theorem fibreFilter_6_13358 : (tList 6).filter (wconf 13358) = [13358] := by
  decide +kernel

theorem fibreFilter_6_13364 : (tList 6).filter (wconf 13364) = [13358] := by
  decide +kernel

theorem fibreFilter_6_13425 : (tList 6).filter (wconf 13425) = [13677] := by
  decide +kernel

theorem fibreFilter_6_13677 : (tList 6).filter (wconf 13677) = [13677] := by
  decide +kernel

theorem fibreFilter_6_14733 : (tList 6).filter (wconf 14733) = [14733] := by
  decide +kernel

theorem fibreFilter_6_15643 : (tList 6).filter (wconf 15643) = [15643] := by
  decide +kernel

theorem fibreFilter_6_15685 : (tList 6).filter (wconf 15685) = [13677, 15643] := by
  decide +kernel

theorem fibreFilter_6_15822 : (tList 6).filter (wconf 15822) = [] := by
  decide +kernel

theorem fibreFilter_6_15910 : (tList 6).filter (wconf 15910) = [15910] := by
  decide +kernel

theorem fibreFilter_6_16046 : (tList 6).filter (wconf 16046) = [13358] := by
  decide +kernel

theorem fibreFilter_6_16125 : (tList 6).filter (wconf 16125) = [] := by
  decide +kernel

theorem fibreFilter_6_16204 : (tList 6).filter (wconf 16204) = [15910] := by
  decide +kernel

theorem fibreFilter_6_1825 : (tList 6).filter (wconf 1825) = [] := by
  decide +kernel

theorem fibreFilter_6_2182 : (tList 6).filter (wconf 2182) = [] := by
  decide +kernel

theorem fibreFilter_6_221 : (tList 6).filter (wconf 221) = [] := by
  decide +kernel

theorem fibreFilter_6_2385 : (tList 6).filter (wconf 2385) = [14733] := by
  decide +kernel

theorem fibreFilter_6_3810 : (tList 6).filter (wconf 3810) = [] := by
  decide +kernel

theorem fibreFilter_6_4092 : (tList 6).filter (wconf 4092) = [6494] := by
  decide +kernel

end FalsifaiC7.TenSide
