/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_11821 : histogramMask 11821 = (true,false) := by
  decide +kernel

theorem mask_11861 : histogramMask 11861 = (true,false) := by
  decide +kernel

theorem mask_11864 : histogramMask 11864 = (true,true) := by
  decide +kernel

theorem mask_11948 : histogramMask 11948 = (true,true) := by
  decide +kernel

theorem mask_11950 : histogramMask 11950 = (true,false) := by
  decide +kernel

theorem mask_11980 : histogramMask 11980 = (true,true) := by
  decide +kernel

theorem mask_12001 : histogramMask 12001 = (true,false) := by
  decide +kernel

theorem mask_12008 : histogramMask 12008 = (true,false) := by
  decide +kernel

theorem mask_12023 : histogramMask 12023 = (true,false) := by
  decide +kernel

theorem mask_12056 : histogramMask 12056 = (true,false) := by
  decide +kernel

theorem mask_12101 : histogramMask 12101 = (true,false) := by
  decide +kernel

theorem mask_12145 : histogramMask 12145 = (true,false) := by
  decide +kernel

theorem mask_12179 : histogramMask 12179 = (true,false) := by
  decide +kernel

theorem mask_12189 : histogramMask 12189 = (true,true) := by
  decide +kernel

theorem mask_12233 : histogramMask 12233 = (true,true) := by
  decide +kernel

theorem mask_12241 : histogramMask 12241 = (true,false) := by
  decide +kernel

theorem mask_12268 : histogramMask 12268 = (true,false) := by
  decide +kernel

theorem mask_12272 : histogramMask 12272 = (true,true) := by
  decide +kernel

theorem mask_12277 : histogramMask 12277 = (false,true) := by
  decide +kernel

theorem mask_12281 : histogramMask 12281 = (false,true) := by
  decide +kernel

theorem mask_12307 : histogramMask 12307 = (true,true) := by
  decide +kernel

theorem mask_12360 : histogramMask 12360 = (true,false) := by
  decide +kernel

theorem mask_12385 : histogramMask 12385 = (true,false) := by
  decide +kernel

theorem mask_12404 : histogramMask 12404 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
