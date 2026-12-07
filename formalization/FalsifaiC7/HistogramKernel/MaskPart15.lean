/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_8543 : histogramMask 8543 = (true,false) := by
  decide +kernel

theorem mask_8556 : histogramMask 8556 = (true,false) := by
  decide +kernel

theorem mask_8572 : histogramMask 8572 = (true,true) := by
  decide +kernel

theorem mask_8596 : histogramMask 8596 = (true,false) := by
  decide +kernel

theorem mask_8601 : histogramMask 8601 = (true,true) := by
  decide +kernel

theorem mask_8606 : histogramMask 8606 = (true,true) := by
  decide +kernel

theorem mask_8610 : histogramMask 8610 = (true,false) := by
  decide +kernel

theorem mask_8645 : histogramMask 8645 = (true,false) := by
  decide +kernel

theorem mask_8689 : histogramMask 8689 = (true,true) := by
  decide +kernel

theorem mask_8706 : histogramMask 8706 = (false,true) := by
  decide +kernel

theorem mask_8733 : histogramMask 8733 = (true,false) := by
  decide +kernel

theorem mask_8773 : histogramMask 8773 = (true,false) := by
  decide +kernel

theorem mask_8784 : histogramMask 8784 = (true,false) := by
  decide +kernel

theorem mask_8821 : histogramMask 8821 = (true,false) := by
  decide +kernel

theorem mask_8862 : histogramMask 8862 = (true,false) := by
  decide +kernel

theorem mask_8913 : histogramMask 8913 = (true,false) := by
  decide +kernel

theorem mask_8924 : histogramMask 8924 = (true,false) := by
  decide +kernel

theorem mask_8958 : histogramMask 8958 = (true,false) := by
  decide +kernel

theorem mask_9002 : histogramMask 9002 = (true,false) := by
  decide +kernel

theorem mask_9041 : histogramMask 9041 = (true,true) := by
  decide +kernel

theorem mask_9046 : histogramMask 9046 = (true,true) := by
  decide +kernel

theorem mask_9062 : histogramMask 9062 = (true,false) := by
  decide +kernel

theorem mask_9089 : histogramMask 9089 = (true,false) := by
  decide +kernel

theorem mask_9092 : histogramMask 9092 = (true,true) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
