/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_10695 : histogramMask 10695 = (true,true) := by
  decide +kernel

theorem mask_10732 : histogramMask 10732 = (true,false) := by
  decide +kernel

theorem mask_10825 : histogramMask 10825 = (true,false) := by
  decide +kernel

theorem mask_10828 : histogramMask 10828 = (true,false) := by
  decide +kernel

theorem mask_10855 : histogramMask 10855 = (true,true) := by
  decide +kernel

theorem mask_10869 : histogramMask 10869 = (true,false) := by
  decide +kernel

theorem mask_10889 : histogramMask 10889 = (true,false) := by
  decide +kernel

theorem mask_10904 : histogramMask 10904 = (true,false) := by
  decide +kernel

theorem mask_10913 : histogramMask 10913 = (true,true) := by
  decide +kernel

theorem mask_10917 : histogramMask 10917 = (true,false) := by
  decide +kernel

theorem mask_10943 : histogramMask 10943 = (true,false) := by
  decide +kernel

theorem mask_10977 : histogramMask 10977 = (true,false) := by
  decide +kernel

theorem mask_11022 : histogramMask 11022 = (true,false) := by
  decide +kernel

theorem mask_11048 : histogramMask 11048 = (false,true) := by
  decide +kernel

theorem mask_11062 : histogramMask 11062 = (false,true) := by
  decide +kernel

theorem mask_11070 : histogramMask 11070 = (true,true) := by
  decide +kernel

theorem mask_11088 : histogramMask 11088 = (true,false) := by
  decide +kernel

theorem mask_11102 : histogramMask 11102 = (true,false) := by
  decide +kernel

theorem mask_11114 : histogramMask 11114 = (true,true) := by
  decide +kernel

theorem mask_11158 : histogramMask 11158 = (true,false) := by
  decide +kernel

theorem mask_11185 : histogramMask 11185 = (true,false) := by
  decide +kernel

theorem mask_11197 : histogramMask 11197 = (true,false) := by
  decide +kernel

theorem mask_11202 : histogramMask 11202 = (true,true) := by
  decide +kernel

theorem mask_11225 : histogramMask 11225 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
