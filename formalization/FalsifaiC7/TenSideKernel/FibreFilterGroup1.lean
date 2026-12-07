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

theorem fibreFilter_0_9681 : (tList 0).filter (wconf 9681) = [7337, 11745, 11698, 12425, 14190] := by
  decide +kernel

theorem fibreFilter_1_10219 : (tList 1).filter (wconf 10219) = [] := by
  decide +kernel

theorem fibreFilter_1_10429 : (tList 1).filter (wconf 10429) = [10436] := by
  decide +kernel

theorem fibreFilter_1_10845 : (tList 1).filter (wconf 10845) = [8444, 13239] := by
  decide +kernel

theorem fibreFilter_1_12277 : (tList 1).filter (wconf 12277) = [] := by
  decide +kernel

theorem fibreFilter_1_12844 : (tList 1).filter (wconf 12844) = [10436, 12887] := by
  decide +kernel

theorem fibreFilter_1_12864 : (tList 1).filter (wconf 12864) = [] := by
  decide +kernel

theorem fibreFilter_1_12888 : (tList 1).filter (wconf 12888) = [12887, 13239] := by
  decide +kernel

theorem fibreFilter_1_13158 : (tList 1).filter (wconf 13158) = [] := by
  decide +kernel

theorem fibreFilter_1_13358 : (tList 1).filter (wconf 13358) = [] := by
  decide +kernel

theorem fibreFilter_1_13364 : (tList 1).filter (wconf 13364) = [] := by
  decide +kernel

theorem fibreFilter_1_13425 : (tList 1).filter (wconf 13425) = [] := by
  decide +kernel

theorem fibreFilter_1_13677 : (tList 1).filter (wconf 13677) = [] := by
  decide +kernel

theorem fibreFilter_1_14733 : (tList 1).filter (wconf 14733) = [] := by
  decide +kernel

theorem fibreFilter_1_15643 : (tList 1).filter (wconf 15643) = [] := by
  decide +kernel

theorem fibreFilter_1_15685 : (tList 1).filter (wconf 15685) = [] := by
  decide +kernel

theorem fibreFilter_1_15822 : (tList 1).filter (wconf 15822) = [1409, 16124] := by
  decide +kernel

theorem fibreFilter_1_15910 : (tList 1).filter (wconf 15910) = [] := by
  decide +kernel

theorem fibreFilter_1_16046 : (tList 1).filter (wconf 16046) = [16388] := by
  decide +kernel

theorem fibreFilter_1_16125 : (tList 1).filter (wconf 16125) = [16124] := by
  decide +kernel

theorem fibreFilter_1_16204 : (tList 1).filter (wconf 16204) = [] := by
  decide +kernel

theorem fibreFilter_1_1825 : (tList 1).filter (wconf 1825) = [1832] := by
  decide +kernel

theorem fibreFilter_1_2182 : (tList 1).filter (wconf 2182) = [1832, 172] := by
  decide +kernel

theorem fibreFilter_1_221 : (tList 1).filter (wconf 221) = [172] := by
  decide +kernel

theorem fibreFilter_1_2385 : (tList 1).filter (wconf 2385) = [] := by
  decide +kernel

theorem fibreFilter_1_3810 : (tList 1).filter (wconf 3810) = [1409, 6504] := by
  decide +kernel

theorem fibreFilter_1_4092 : (tList 1).filter (wconf 4092) = [] := by
  decide +kernel

theorem fibreFilter_1_5408 : (tList 1).filter (wconf 5408) = [5751] := by
  decide +kernel

theorem fibreFilter_1_6093 : (tList 1).filter (wconf 6093) = [5751, 8444] := by
  decide +kernel

theorem fibreFilter_1_6110 : (tList 1).filter (wconf 6110) = [3660] := by
  decide +kernel

theorem fibreFilter_1_6494 : (tList 1).filter (wconf 6494) = [] := by
  decide +kernel

theorem fibreFilter_1_6846 : (tList 1).filter (wconf 6846) = [7189, 6504] := by
  decide +kernel

end FalsifaiC7.TenSide
