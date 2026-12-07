/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_15180 : histogramMask 15180 = (true,true) := by
  decide +kernel

theorem mask_15191 : histogramMask 15191 = (true,false) := by
  decide +kernel

theorem mask_15231 : histogramMask 15231 = (true,false) := by
  decide +kernel

theorem mask_15263 : histogramMask 15263 = (true,true) := by
  decide +kernel

theorem mask_15267 : histogramMask 15267 = (true,false) := by
  decide +kernel

theorem mask_15268 : histogramMask 15268 = (true,false) := by
  decide +kernel

theorem mask_15287 : histogramMask 15287 = (true,false) := by
  decide +kernel

theorem mask_15307 : histogramMask 15307 = (true,true) := by
  decide +kernel

theorem mask_15351 : histogramMask 15351 = (true,true) := by
  decide +kernel

theorem mask_15363 : histogramMask 15363 = (false,true) := by
  decide +kernel

theorem mask_15376 : histogramMask 15376 = (false,true) := by
  decide +kernel

theorem mask_15386 : histogramMask 15386 = (true,false) := by
  decide +kernel

theorem mask_15439 : histogramMask 15439 = (true,false) := by
  decide +kernel

theorem mask_15480 : histogramMask 15480 = (true,false) := by
  decide +kernel

theorem mask_15490 : histogramMask 15490 = (true,true) := by
  decide +kernel

theorem mask_15507 : histogramMask 15507 = (false,true) := by
  decide +kernel

theorem mask_15520 : histogramMask 15520 = (true,false) := by
  decide +kernel

theorem mask_15547 : histogramMask 15547 = (true,false) := by
  decide +kernel

theorem mask_15576 : histogramMask 15576 = (true,false) := by
  decide +kernel

theorem mask_15620 : histogramMask 15620 = (true,true) := by
  decide +kernel

theorem mask_15643 : histogramMask 15643 = (true,false) := by
  decide +kernel

theorem mask_15657 : histogramMask 15657 = (false,true) := by
  decide +kernel

theorem mask_15664 : histogramMask 15664 = (true,true) := by
  decide +kernel

theorem mask_15683 : histogramMask 15683 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
