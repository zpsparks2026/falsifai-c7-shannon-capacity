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

theorem fibreFilter_0_10219 : (tList 0).filter (wconf 10219) = [] := by
  decide +kernel

theorem fibreFilter_0_10429 : (tList 0).filter (wconf 10429) = [8069, 7973, 10465, 10029, 10828, 12425, 12788] := by
  decide +kernel

theorem fibreFilter_0_10845 : (tList 0).filter (wconf 10845) = [8492, 8452, 10452, 12944, 13581, 12904, 13541] := by
  decide +kernel

theorem fibreFilter_0_12277 : (tList 0).filter (wconf 12277) = [] := by
  decide +kernel

theorem fibreFilter_0_12844 : (tList 0).filter (wconf 12844) = [10499, 10185, 10828, 12459, 13144, 14958, 15287] := by
  decide +kernel

theorem fibreFilter_0_12864 : (tList 0).filter (wconf 12864) = [] := by
  decide +kernel

theorem fibreFilter_0_12888 : (tList 0).filter (wconf 12888) = [10096, 10185, 12944, 12637, 13273] := by
  decide +kernel

theorem fibreFilter_0_13158 : (tList 0).filter (wconf 13158) = [] := by
  decide +kernel

theorem fibreFilter_0_13358 : (tList 0).filter (wconf 13358) = [] := by
  decide +kernel

theorem fibreFilter_0_13364 : (tList 0).filter (wconf 13364) = [] := by
  decide +kernel

theorem fibreFilter_0_13425 : (tList 0).filter (wconf 13425) = [] := by
  decide +kernel

theorem fibreFilter_0_13677 : (tList 0).filter (wconf 13677) = [] := by
  decide +kernel

theorem fibreFilter_0_14733 : (tList 0).filter (wconf 14733) = [] := by
  decide +kernel

theorem fibreFilter_0_15643 : (tList 0).filter (wconf 15643) = [] := by
  decide +kernel

theorem fibreFilter_0_15685 : (tList 0).filter (wconf 15685) = [] := by
  decide +kernel

theorem fibreFilter_0_15822 : (tList 0).filter (wconf 15822) = [1802, 13672, 15828, 16157, 15520, 16460, 15480] := by
  decide +kernel

theorem fibreFilter_0_15910 : (tList 0).filter (wconf 15910) = [] := by
  decide +kernel

theorem fibreFilter_0_16046 : (tList 0).filter (wconf 16046) = [16040] := by
  decide +kernel

theorem fibreFilter_0_16125 : (tList 0).filter (wconf 16125) = [2069, 1433, 1762, 13781, 14110, 15788, 16460] := by
  decide +kernel

theorem fibreFilter_0_16204 : (tList 0).filter (wconf 16204) = [] := by
  decide +kernel

theorem fibreFilter_0_1825 : (tList 0).filter (wconf 1825) = [1433, 4561, 3925, 4281, 16280] := by
  decide +kernel

theorem fibreFilter_0_2182 : (tList 0).filter (wconf 2182) = [2232, 1789, 4281, 2476, 4192, 16636, 14488] := by
  decide +kernel

theorem fibreFilter_0_221 : (tList 0).filter (wconf 221) = [556, 2321, 516, 2334, 3008, 3021, 16636] := by
  decide +kernel

theorem fibreFilter_0_2385 : (tList 0).filter (wconf 2385) = [] := by
  decide +kernel

theorem fibreFilter_0_3810 : (tList 0).filter (wconf 3810) = [1802, 3802, 4105, 6254, 6610] := by
  decide +kernel

theorem fibreFilter_0_4092 : (tList 0).filter (wconf 4092) = [] := by
  decide +kernel

theorem fibreFilter_0_5408 : (tList 0).filter (wconf 5408) = [3008, 5008, 8096, 7460, 7816] := by
  decide +kernel

theorem fibreFilter_0_6093 : (tList 0).filter (wconf 6093) = [3684, 3735, 3644, 4041, 8096, 8543, 8452] := by
  decide +kernel

theorem fibreFilter_0_6110 : (tList 0).filter (wconf 6110) = [8505] := by
  decide +kernel

theorem fibreFilter_0_6494 : (tList 0).filter (wconf 6494) = [] := by
  decide +kernel

theorem fibreFilter_0_6846 : (tList 0).filter (wconf 6846) = [4781, 3802, 4054, 4158, 9596, 8610, 8862] := by
  decide +kernel

theorem fibreFilter_0_7525 : (tList 0).filter (wconf 7525) = [5468, 5424, 9576, 9596, 10263, 10276, 11698] := by
  decide +kernel

end FalsifaiC7.TenSide
