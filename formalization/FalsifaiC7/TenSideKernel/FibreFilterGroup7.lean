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

theorem fibreFilter_6_5408 : (tList 6).filter (wconf 5408) = [] := by
  decide +kernel

theorem fibreFilter_6_6093 : (tList 6).filter (wconf 6093) = [] := by
  decide +kernel

theorem fibreFilter_6_6110 : (tList 6).filter (wconf 6110) = [6494] := by
  decide +kernel

theorem fibreFilter_6_6494 : (tList 6).filter (wconf 6494) = [6494] := by
  decide +kernel

theorem fibreFilter_6_6846 : (tList 6).filter (wconf 6846) = [] := by
  decide +kernel

theorem fibreFilter_6_7525 : (tList 6).filter (wconf 7525) = [10219] := by
  decide +kernel

theorem fibreFilter_6_9681 : (tList 6).filter (wconf 9681) = [] := by
  decide +kernel


end FalsifaiC7.TenSide
