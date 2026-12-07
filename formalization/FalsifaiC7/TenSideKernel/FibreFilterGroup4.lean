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

theorem fibreFilter_3_6494 : (tList 3).filter (wconf 6494) = [] := by
  decide +kernel

theorem fibreFilter_3_6846 : (tList 3).filter (wconf 6846) = [] := by
  decide +kernel

theorem fibreFilter_3_7525 : (tList 3).filter (wconf 7525) = [] := by
  decide +kernel

theorem fibreFilter_3_9681 : (tList 3).filter (wconf 9681) = [] := by
  decide +kernel

theorem fibreFilter_4_10219 : (tList 4).filter (wconf 10219) = [10219] := by
  decide +kernel

theorem fibreFilter_4_10429 : (tList 4).filter (wconf 10429) = [] := by
  decide +kernel

theorem fibreFilter_4_10845 : (tList 4).filter (wconf 10845) = [] := by
  decide +kernel

theorem fibreFilter_4_12277 : (tList 4).filter (wconf 12277) = [10219] := by
  decide +kernel

theorem fibreFilter_4_12844 : (tList 4).filter (wconf 12844) = [15643] := by
  decide +kernel

theorem fibreFilter_4_12864 : (tList 4).filter (wconf 12864) = [12864] := by
  decide +kernel

theorem fibreFilter_4_12888 : (tList 4).filter (wconf 12888) = [] := by
  decide +kernel

theorem fibreFilter_4_13158 : (tList 4).filter (wconf 13158) = [12864] := by
  decide +kernel

theorem fibreFilter_4_13358 : (tList 4).filter (wconf 13358) = [13358] := by
  decide +kernel

theorem fibreFilter_4_13364 : (tList 4).filter (wconf 13364) = [13358] := by
  decide +kernel

theorem fibreFilter_4_13425 : (tList 4).filter (wconf 13425) = [13425] := by
  decide +kernel

theorem fibreFilter_4_13677 : (tList 4).filter (wconf 13677) = [13425] := by
  decide +kernel

theorem fibreFilter_4_14733 : (tList 4).filter (wconf 14733) = [2385] := by
  decide +kernel

theorem fibreFilter_4_15643 : (tList 4).filter (wconf 15643) = [15643] := by
  decide +kernel

theorem fibreFilter_4_15685 : (tList 4).filter (wconf 15685) = [15643] := by
  decide +kernel

theorem fibreFilter_4_15822 : (tList 4).filter (wconf 15822) = [] := by
  decide +kernel

theorem fibreFilter_4_15910 : (tList 4).filter (wconf 15910) = [16204] := by
  decide +kernel

theorem fibreFilter_4_16046 : (tList 4).filter (wconf 16046) = [13358] := by
  decide +kernel

theorem fibreFilter_4_16125 : (tList 4).filter (wconf 16125) = [] := by
  decide +kernel

theorem fibreFilter_4_16204 : (tList 4).filter (wconf 16204) = [16204] := by
  decide +kernel

theorem fibreFilter_4_1825 : (tList 4).filter (wconf 1825) = [] := by
  decide +kernel

theorem fibreFilter_4_2182 : (tList 4).filter (wconf 2182) = [16204] := by
  decide +kernel

theorem fibreFilter_4_221 : (tList 4).filter (wconf 221) = [] := by
  decide +kernel

theorem fibreFilter_4_2385 : (tList 4).filter (wconf 2385) = [2385] := by
  decide +kernel

theorem fibreFilter_4_3810 : (tList 4).filter (wconf 3810) = [] := by
  decide +kernel

theorem fibreFilter_4_4092 : (tList 4).filter (wconf 4092) = [6494] := by
  decide +kernel

theorem fibreFilter_4_5408 : (tList 4).filter (wconf 5408) = [] := by
  decide +kernel

theorem fibreFilter_4_6093 : (tList 4).filter (wconf 6093) = [] := by
  decide +kernel

end FalsifaiC7.TenSide
