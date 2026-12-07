/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_15685 : histogramMask 15685 = (true,false) := by
  decide +kernel

theorem mask_15708 : histogramMask 15708 = (true,true) := by
  decide +kernel

theorem mask_15738 : histogramMask 15738 = (true,true) := by
  decide +kernel

theorem mask_15788 : histogramMask 15788 = (true,false) := by
  decide +kernel

theorem mask_15828 : histogramMask 15828 = (true,false) := by
  decide +kernel

theorem mask_15866 : histogramMask 15866 = (true,false) := by
  decide +kernel

theorem mask_15910 : histogramMask 15910 = (false,true) := by
  decide +kernel

theorem mask_15924 : histogramMask 15924 = (true,false) := by
  decide +kernel

theorem mask_15948 : histogramMask 15948 = (true,true) := by
  decide +kernel

theorem mask_15953 : histogramMask 15953 = (true,true) := by
  decide +kernel

theorem mask_15992 : histogramMask 15992 = (true,true) := by
  decide +kernel

theorem mask_16000 : histogramMask 16000 = (false,true) := by
  decide +kernel

theorem mask_16013 : histogramMask 16013 = (true,false) := by
  decide +kernel

theorem mask_16040 : histogramMask 16040 = (false,true) := by
  decide +kernel

theorem mask_16043 : histogramMask 16043 = (true,true) := by
  decide +kernel

theorem mask_16046 : histogramMask 16046 = (false,true) := by
  decide +kernel

theorem mask_16091 : histogramMask 16091 = (false,true) := by
  decide +kernel

theorem mask_16104 : histogramMask 16104 = (false,true) := by
  decide +kernel

theorem mask_16124 : histogramMask 16124 = (true,false) := by
  decide +kernel

theorem mask_16144 : histogramMask 16144 = (true,false) := by
  decide +kernel

theorem mask_16157 : histogramMask 16157 = (true,false) := by
  decide +kernel

theorem mask_16175 : histogramMask 16175 = (true,true) := by
  decide +kernel

theorem mask_16184 : histogramMask 16184 = (true,false) := by
  decide +kernel

theorem mask_16204 : histogramMask 16204 = (false,true) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
