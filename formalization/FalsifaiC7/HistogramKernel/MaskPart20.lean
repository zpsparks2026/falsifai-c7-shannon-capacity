/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_11248 : histogramMask 11248 = (true,true) := by
  decide +kernel

theorem mask_11283 : histogramMask 11283 = (true,true) := by
  decide +kernel

theorem mask_11329 : histogramMask 11329 = (true,false) := by
  decide +kernel

theorem mask_11369 : histogramMask 11369 = (true,false) := by
  decide +kernel

theorem mask_11373 : histogramMask 11373 = (true,true) := by
  decide +kernel

theorem mask_11417 : histogramMask 11417 = (true,false) := by
  decide +kernel

theorem mask_11465 : histogramMask 11465 = (true,false) := by
  decide +kernel

theorem mask_11510 : histogramMask 11510 = (true,false) := by
  decide +kernel

theorem mask_11541 : histogramMask 11541 = (true,false) := by
  decide +kernel

theorem mask_11554 : histogramMask 11554 = (true,false) := by
  decide +kernel

theorem mask_11581 : histogramMask 11581 = (true,false) := by
  decide +kernel

theorem mask_11594 : histogramMask 11594 = (true,false) := by
  decide +kernel

theorem mask_11605 : histogramMask 11605 = (true,true) := by
  decide +kernel

theorem mask_11628 : histogramMask 11628 = (true,true) := by
  decide +kernel

theorem mask_11632 : histogramMask 11632 = (false,true) := by
  decide +kernel

theorem mask_11642 : histogramMask 11642 = (true,false) := by
  decide +kernel

theorem mask_11645 : histogramMask 11645 = (true,false) := by
  decide +kernel

theorem mask_11681 : histogramMask 11681 = (true,true) := by
  decide +kernel

theorem mask_11685 : histogramMask 11685 = (true,false) := by
  decide +kernel

theorem mask_11698 : histogramMask 11698 = (true,false) := by
  decide +kernel

theorem mask_11725 : histogramMask 11725 = (true,false) := by
  decide +kernel

theorem mask_11745 : histogramMask 11745 = (true,false) := by
  decide +kernel

theorem mask_11769 : histogramMask 11769 = (true,false) := by
  decide +kernel

theorem mask_11813 : histogramMask 11813 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
