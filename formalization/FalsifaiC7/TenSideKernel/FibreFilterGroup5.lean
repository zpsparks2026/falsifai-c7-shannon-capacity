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

theorem fibreFilter_4_6110 : (tList 4).filter (wconf 6110) = [6494] := by
  decide +kernel

theorem fibreFilter_4_6494 : (tList 4).filter (wconf 6494) = [6494] := by
  decide +kernel

theorem fibreFilter_4_6846 : (tList 4).filter (wconf 6846) = [] := by
  decide +kernel

theorem fibreFilter_4_7525 : (tList 4).filter (wconf 7525) = [10219] := by
  decide +kernel

theorem fibreFilter_4_9681 : (tList 4).filter (wconf 9681) = [] := by
  decide +kernel

theorem fibreFilter_5_10219 : (tList 5).filter (wconf 10219) = [12277] := by
  decide +kernel

theorem fibreFilter_5_10429 : (tList 5).filter (wconf 10429) = [] := by
  decide +kernel

theorem fibreFilter_5_10845 : (tList 5).filter (wconf 10845) = [] := by
  decide +kernel

theorem fibreFilter_5_12277 : (tList 5).filter (wconf 12277) = [12277] := by
  decide +kernel

theorem fibreFilter_5_12844 : (tList 5).filter (wconf 12844) = [] := by
  decide +kernel

theorem fibreFilter_5_12864 : (tList 5).filter (wconf 12864) = [13158] := by
  decide +kernel

theorem fibreFilter_5_12888 : (tList 5).filter (wconf 12888) = [] := by
  decide +kernel

theorem fibreFilter_5_13158 : (tList 5).filter (wconf 13158) = [13158] := by
  decide +kernel

theorem fibreFilter_5_13358 : (tList 5).filter (wconf 13358) = [13364] := by
  decide +kernel

theorem fibreFilter_5_13364 : (tList 5).filter (wconf 13364) = [13364] := by
  decide +kernel

theorem fibreFilter_5_13425 : (tList 5).filter (wconf 13425) = [13425] := by
  decide +kernel

theorem fibreFilter_5_13677 : (tList 5).filter (wconf 13677) = [13425, 15685] := by
  decide +kernel

theorem fibreFilter_5_14733 : (tList 5).filter (wconf 14733) = [2385, 12277] := by
  decide +kernel

theorem fibreFilter_5_15643 : (tList 5).filter (wconf 15643) = [15685] := by
  decide +kernel

theorem fibreFilter_5_15685 : (tList 5).filter (wconf 15685) = [15685] := by
  decide +kernel

theorem fibreFilter_5_15822 : (tList 5).filter (wconf 15822) = [13364] := by
  decide +kernel

theorem fibreFilter_5_15910 : (tList 5).filter (wconf 15910) = [13158, 16204] := by
  decide +kernel

theorem fibreFilter_5_16046 : (tList 5).filter (wconf 16046) = [] := by
  decide +kernel

theorem fibreFilter_5_16125 : (tList 5).filter (wconf 16125) = [] := by
  decide +kernel

theorem fibreFilter_5_16204 : (tList 5).filter (wconf 16204) = [16204] := by
  decide +kernel

theorem fibreFilter_5_1825 : (tList 5).filter (wconf 1825) = [] := by
  decide +kernel

theorem fibreFilter_5_2182 : (tList 5).filter (wconf 2182) = [16204] := by
  decide +kernel

theorem fibreFilter_5_221 : (tList 5).filter (wconf 221) = [] := by
  decide +kernel

theorem fibreFilter_5_2385 : (tList 5).filter (wconf 2385) = [2385] := by
  decide +kernel

theorem fibreFilter_5_3810 : (tList 5).filter (wconf 3810) = [] := by
  decide +kernel

theorem fibreFilter_5_4092 : (tList 5).filter (wconf 4092) = [4092] := by
  decide +kernel

theorem fibreFilter_5_5408 : (tList 5).filter (wconf 5408) = [] := by
  decide +kernel

end FalsifaiC7.TenSide
