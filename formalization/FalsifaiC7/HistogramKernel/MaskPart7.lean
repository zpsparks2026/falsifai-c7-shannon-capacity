/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_3905 : histogramMask 3905 = (true,true) := by
  decide +kernel

theorem mask_3925 : histogramMask 3925 = (true,false) := by
  decide +kernel

theorem mask_3937 : histogramMask 3937 = (true,true) := by
  decide +kernel

theorem mask_3981 : histogramMask 3981 = (true,false) := by
  decide +kernel

theorem mask_4014 : histogramMask 4014 = (true,false) := by
  decide +kernel

theorem mask_4025 : histogramMask 4025 = (true,false) := by
  decide +kernel

theorem mask_4041 : histogramMask 4041 = (true,false) := by
  decide +kernel

theorem mask_4054 : histogramMask 4054 = (true,false) := by
  decide +kernel

theorem mask_4092 : histogramMask 4092 = (true,false) := by
  decide +kernel

theorem mask_4105 : histogramMask 4105 = (true,false) := by
  decide +kernel

theorem mask_4158 : histogramMask 4158 = (true,false) := by
  decide +kernel

theorem mask_4162 : histogramMask 4162 = (true,false) := by
  decide +kernel

theorem mask_4192 : histogramMask 4192 = (true,false) := by
  decide +kernel

theorem mask_4213 : histogramMask 4213 = (true,true) := by
  decide +kernel

theorem mask_4250 : histogramMask 4250 = (true,false) := by
  decide +kernel

theorem mask_4254 : histogramMask 4254 = (false,true) := by
  decide +kernel

theorem mask_4281 : histogramMask 4281 = (true,false) := by
  decide +kernel

theorem mask_4294 : histogramMask 4294 = (true,false) := by
  decide +kernel

theorem mask_4321 : histogramMask 4321 = (true,false) := by
  decide +kernel

theorem mask_4333 : histogramMask 4333 = (true,true) := by
  decide +kernel

theorem mask_4338 : histogramMask 4338 = (true,false) := by
  decide +kernel

theorem mask_4377 : histogramMask 4377 = (true,false) := by
  decide +kernel

theorem mask_4412 : histogramMask 4412 = (true,false) := by
  decide +kernel

theorem mask_4472 : histogramMask 4472 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
