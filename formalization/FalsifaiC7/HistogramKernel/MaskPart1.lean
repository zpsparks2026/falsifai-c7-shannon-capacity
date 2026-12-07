/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_580 : histogramMask 580 = (true,true) := by
  decide +kernel

theorem mask_596 : histogramMask 596 = (true,false) := by
  decide +kernel

theorem mask_617 : histogramMask 617 = (true,true) := by
  decide +kernel

theorem mask_647 : histogramMask 647 = (true,false) := by
  decide +kernel

theorem mask_700 : histogramMask 700 = (true,false) := by
  decide +kernel

theorem mask_720 : histogramMask 720 = (true,false) := by
  decide +kernel

theorem mask_744 : histogramMask 744 = (true,false) := by
  decide +kernel

theorem mask_788 : histogramMask 788 = (true,false) := by
  decide +kernel

theorem mask_796 : histogramMask 796 = (true,false) := by
  decide +kernel

theorem mask_836 : histogramMask 836 = (true,false) := by
  decide +kernel

theorem mask_839 : histogramMask 839 = (true,false) := by
  decide +kernel

theorem mask_912 : histogramMask 912 = (true,false) := by
  decide +kernel

theorem mask_925 : histogramMask 925 = (true,false) := by
  decide +kernel

theorem mask_952 : histogramMask 952 = (true,false) := by
  decide +kernel

theorem mask_955 : histogramMask 955 = (true,false) := by
  decide +kernel

theorem mask_969 : histogramMask 969 = (true,true) := by
  decide +kernel

theorem mask_972 : histogramMask 972 = (false,true) := by
  decide +kernel

theorem mask_999 : histogramMask 999 = (true,true) := by
  decide +kernel

theorem mask_1003 : histogramMask 1003 = (true,false) := by
  decide +kernel

theorem mask_1016 : histogramMask 1016 = (true,false) := by
  decide +kernel

theorem mask_1052 : histogramMask 1052 = (true,true) := by
  decide +kernel

theorem mask_1057 : histogramMask 1057 = (true,true) := by
  decide +kernel

theorem mask_1076 : histogramMask 1076 = (true,false) := by
  decide +kernel

theorem mask_1096 : histogramMask 1096 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
