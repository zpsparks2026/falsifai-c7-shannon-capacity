/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_10204 : histogramMask 10204 = (true,false) := by
  decide +kernel

theorem mask_10219 : histogramMask 10219 = (false,true) := by
  decide +kernel

theorem mask_10263 : histogramMask 10263 = (true,false) := by
  decide +kernel

theorem mask_10276 : histogramMask 10276 = (true,false) := by
  decide +kernel

theorem mask_10281 : histogramMask 10281 = (true,false) := by
  decide +kernel

theorem mask_10288 : histogramMask 10288 = (true,false) := by
  decide +kernel

theorem mask_10292 : histogramMask 10292 = (true,false) := by
  decide +kernel

theorem mask_10385 : histogramMask 10385 = (true,false) := by
  decide +kernel

theorem mask_10412 : histogramMask 10412 = (true,false) := by
  decide +kernel

theorem mask_10425 : histogramMask 10425 = (true,false) := by
  decide +kernel

theorem mask_10436 : histogramMask 10436 = (true,false) := by
  decide +kernel

theorem mask_10452 : histogramMask 10452 = (true,false) := by
  decide +kernel

theorem mask_10465 : histogramMask 10465 = (true,false) := by
  decide +kernel

theorem mask_10473 : histogramMask 10473 = (true,false) := by
  decide +kernel

theorem mask_10499 : histogramMask 10499 = (true,false) := by
  decide +kernel

theorem mask_10512 : histogramMask 10512 = (true,true) := by
  decide +kernel

theorem mask_10517 : histogramMask 10517 = (true,false) := by
  decide +kernel

theorem mask_10556 : histogramMask 10556 = (true,true) := by
  decide +kernel

theorem mask_10590 : histogramMask 10590 = (true,false) := by
  decide +kernel

theorem mask_10591 : histogramMask 10591 = (true,false) := by
  decide +kernel

theorem mask_10644 : histogramMask 10644 = (true,true) := by
  decide +kernel

theorem mask_10652 : histogramMask 10652 = (false,true) := by
  decide +kernel

theorem mask_10665 : histogramMask 10665 = (false,true) := by
  decide +kernel

theorem mask_10692 : histogramMask 10692 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
