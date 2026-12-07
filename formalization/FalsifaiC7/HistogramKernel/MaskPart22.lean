/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_12412 : histogramMask 12412 = (true,false) := by
  decide +kernel

theorem mask_12425 : histogramMask 12425 = (true,false) := by
  decide +kernel

theorem mask_12448 : histogramMask 12448 = (true,false) := by
  decide +kernel

theorem mask_12459 : histogramMask 12459 = (true,false) := by
  decide +kernel

theorem mask_12541 : histogramMask 12541 = (true,false) := by
  decide +kernel

theorem mask_12548 : histogramMask 12548 = (true,false) := by
  decide +kernel

theorem mask_12585 : histogramMask 12585 = (true,false) := by
  decide +kernel

theorem mask_12629 : histogramMask 12629 = (true,true) := by
  decide +kernel

theorem mask_12637 : histogramMask 12637 = (true,false) := by
  decide +kernel

theorem mask_12646 : histogramMask 12646 = (true,false) := by
  decide +kernel

theorem mask_12659 : histogramMask 12659 = (true,false) := by
  decide +kernel

theorem mask_12692 : histogramMask 12692 = (true,false) := by
  decide +kernel

theorem mask_12712 : histogramMask 12712 = (true,true) := by
  decide +kernel

theorem mask_12756 : histogramMask 12756 = (true,true) := by
  decide +kernel

theorem mask_12788 : histogramMask 12788 = (true,false) := by
  decide +kernel

theorem mask_12800 : histogramMask 12800 = (true,false) := by
  decide +kernel

theorem mask_12864 : histogramMask 12864 = (false,true) := by
  decide +kernel

theorem mask_12877 : histogramMask 12877 = (true,false) := by
  decide +kernel

theorem mask_12887 : histogramMask 12887 = (true,false) := by
  decide +kernel

theorem mask_12904 : histogramMask 12904 = (true,false) := by
  decide +kernel

theorem mask_12917 : histogramMask 12917 = (true,false) := by
  decide +kernel

theorem mask_12944 : histogramMask 12944 = (true,false) := by
  decide +kernel

theorem mask_12981 : histogramMask 12981 = (true,true) := by
  decide +kernel

theorem mask_13002 : histogramMask 13002 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
