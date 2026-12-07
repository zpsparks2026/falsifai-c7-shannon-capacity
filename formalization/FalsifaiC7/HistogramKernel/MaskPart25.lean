/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_14028 : histogramMask 14028 = (false,true) := by
  decide +kernel

theorem mask_14048 : histogramMask 14048 = (false,true) := by
  decide +kernel

theorem mask_14053 : histogramMask 14053 = (true,true) := by
  decide +kernel

theorem mask_14106 : histogramMask 14106 = (true,true) := by
  decide +kernel

theorem mask_14110 : histogramMask 14110 = (true,false) := by
  decide +kernel

theorem mask_14150 : histogramMask 14150 = (true,false) := by
  decide +kernel

theorem mask_14177 : histogramMask 14177 = (true,false) := by
  decide +kernel

theorem mask_14190 : histogramMask 14190 = (true,false) := by
  decide +kernel

theorem mask_14194 : histogramMask 14194 = (true,true) := by
  decide +kernel

theorem mask_14217 : histogramMask 14217 = (true,false) := by
  decide +kernel

theorem mask_14233 : histogramMask 14233 = (true,true) := by
  decide +kernel

theorem mask_14238 : histogramMask 14238 = (true,true) := by
  decide +kernel

theorem mask_14277 : histogramMask 14277 = (true,false) := by
  decide +kernel

theorem mask_14313 : histogramMask 14313 = (false,true) := by
  decide +kernel

theorem mask_14328 : histogramMask 14328 = (true,true) := by
  decide +kernel

theorem mask_14363 : histogramMask 14363 = (true,true) := by
  decide +kernel

theorem mask_14426 : histogramMask 14426 = (true,false) := by
  decide +kernel

theorem mask_14427 : histogramMask 14427 = (true,true) := by
  decide +kernel

theorem mask_14471 : histogramMask 14471 = (true,true) := by
  decide +kernel

theorem mask_14488 : histogramMask 14488 = (true,false) := by
  decide +kernel

theorem mask_14515 : histogramMask 14515 = (true,false) := by
  decide +kernel

theorem mask_14555 : histogramMask 14555 = (true,false) := by
  decide +kernel

theorem mask_14566 : histogramMask 14566 = (true,false) := by
  decide +kernel

theorem mask_14603 : histogramMask 14603 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
