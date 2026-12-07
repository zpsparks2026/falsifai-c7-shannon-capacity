/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_13011 : histogramMask 13011 = (true,true) := by
  decide +kernel

theorem mask_13016 : histogramMask 13016 = (true,true) := by
  decide +kernel

theorem mask_13048 : histogramMask 13048 = (true,false) := by
  decide +kernel

theorem mask_13068 : histogramMask 13068 = (false,true) := by
  decide +kernel

theorem mask_13069 : histogramMask 13069 = (true,true) := by
  decide +kernel

theorem mask_13108 : histogramMask 13108 = (true,true) := by
  decide +kernel

theorem mask_13110 : histogramMask 13110 = (true,true) := by
  decide +kernel

theorem mask_13113 : histogramMask 13113 = (true,true) := by
  decide +kernel

theorem mask_13144 : histogramMask 13144 = (true,false) := by
  decide +kernel

theorem mask_13158 : histogramMask 13158 = (false,true) := by
  decide +kernel

theorem mask_13184 : histogramMask 13184 = (true,false) := by
  decide +kernel

theorem mask_13195 : histogramMask 13195 = (true,false) := by
  decide +kernel

theorem mask_13239 : histogramMask 13239 = (true,true) := by
  decide +kernel

theorem mask_13273 : histogramMask 13273 = (true,false) := by
  decide +kernel

theorem mask_13300 : histogramMask 13300 = (false,true) := by
  decide +kernel

theorem mask_13320 : histogramMask 13320 = (true,false) := by
  decide +kernel

theorem mask_13358 : histogramMask 13358 = (false,true) := by
  decide +kernel

theorem mask_13362 : histogramMask 13362 = (true,true) := by
  decide +kernel

theorem mask_13364 : histogramMask 13364 = (false,true) := by
  decide +kernel

theorem mask_13368 : histogramMask 13368 = (true,true) := by
  decide +kernel

theorem mask_13404 : histogramMask 13404 = (true,true) := by
  decide +kernel

theorem mask_13425 : histogramMask 13425 = (false,true) := by
  decide +kernel

theorem mask_13441 : histogramMask 13441 = (true,true) := by
  decide +kernel

theorem mask_13485 : histogramMask 13485 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
