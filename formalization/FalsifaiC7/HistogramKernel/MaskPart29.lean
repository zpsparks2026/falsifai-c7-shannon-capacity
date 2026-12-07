/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_16261 : histogramMask 16261 = (true,false) := by
  decide +kernel

theorem mask_16280 : histogramMask 16280 = (true,false) := by
  decide +kernel

theorem mask_16305 : histogramMask 16305 = (true,true) := by
  decide +kernel

theorem mask_16320 : histogramMask 16320 = (true,false) := by
  decide +kernel

theorem mask_16349 : histogramMask 16349 = (true,true) := by
  decide +kernel

theorem mask_16388 : histogramMask 16388 = (true,true) := by
  decide +kernel

theorem mask_16400 : histogramMask 16400 = (true,true) := by
  decide +kernel

theorem mask_16402 : histogramMask 16402 = (true,false) := by
  decide +kernel

theorem mask_16423 : histogramMask 16423 = (true,true) := by
  decide +kernel

theorem mask_16449 : histogramMask 16449 = (false,true) := by
  decide +kernel

theorem mask_16460 : histogramMask 16460 = (true,false) := by
  decide +kernel

theorem mask_16464 : histogramMask 16464 = (false,true) := by
  decide +kernel

theorem mask_16483 : histogramMask 16483 = (true,false) := by
  decide +kernel

theorem mask_16520 : histogramMask 16520 = (true,true) := by
  decide +kernel

theorem mask_16564 : histogramMask 16564 = (true,false) := by
  decide +kernel

theorem mask_16609 : histogramMask 16609 = (true,false) := by
  decide +kernel

theorem mask_16636 : histogramMask 16636 = (true,false) := by
  decide +kernel

theorem mask_16649 : histogramMask 16649 = (true,false) := by
  decide +kernel

theorem mask_16657 : histogramMask 16657 = (true,false) := by
  decide +kernel

theorem mask_16676 : histogramMask 16676 = (true,false) := by
  decide +kernel

theorem mask_16708 : histogramMask 16708 = (true,true) := by
  decide +kernel

theorem mask_16745 : histogramMask 16745 = (true,true) := by
  decide +kernel

theorem mask_16767 : histogramMask 16767 = (true,false) := by
  decide +kernel

theorem mask_16775 : histogramMask 16775 = (true,true) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
