/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_14631 : histogramMask 14631 = (false,true) := by
  decide +kernel

theorem mask_14644 : histogramMask 14644 = (true,false) := by
  decide +kernel

theorem mask_14696 : histogramMask 14696 = (true,false) := by
  decide +kernel

theorem mask_14722 : histogramMask 14722 = (false,true) := by
  decide +kernel

theorem mask_14731 : histogramMask 14731 = (true,true) := by
  decide +kernel

theorem mask_14733 : histogramMask 14733 = (false,true) := by
  decide +kernel

theorem mask_14735 : histogramMask 14735 = (true,false) := by
  decide +kernel

theorem mask_14784 : histogramMask 14784 = (true,false) := by
  decide +kernel

theorem mask_14823 : histogramMask 14823 = (true,true) := by
  decide +kernel

theorem mask_14828 : histogramMask 14828 = (true,true) := by
  decide +kernel

theorem mask_14844 : histogramMask 14844 = (true,false) := by
  decide +kernel

theorem mask_14871 : histogramMask 14871 = (true,false) := by
  decide +kernel

theorem mask_14874 : histogramMask 14874 = (true,true) := by
  decide +kernel

theorem mask_14884 : histogramMask 14884 = (true,false) := by
  decide +kernel

theorem mask_14911 : histogramMask 14911 = (true,false) := by
  decide +kernel

theorem mask_14955 : histogramMask 14955 = (true,false) := by
  decide +kernel

theorem mask_14958 : histogramMask 14958 = (true,false) := by
  decide +kernel

theorem mask_14999 : histogramMask 14999 = (true,false) := by
  decide +kernel

theorem mask_15049 : histogramMask 15049 = (true,false) := by
  decide +kernel

theorem mask_15083 : histogramMask 15083 = (true,true) := by
  decide +kernel

theorem mask_15111 : histogramMask 15111 = (true,false) := by
  decide +kernel

theorem mask_15124 : histogramMask 15124 = (false,true) := by
  decide +kernel

theorem mask_15136 : histogramMask 15136 = (true,true) := by
  decide +kernel

theorem mask_15151 : histogramMask 15151 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
