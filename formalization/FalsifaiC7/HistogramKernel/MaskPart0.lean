/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_24 : histogramMask 24 = (false,true) := by
  decide +kernel

theorem mask_37 : histogramMask 37 = (true,false) := by
  decide +kernel

theorem mask_45 : histogramMask 45 = (true,false) := by
  decide +kernel

theorem mask_64 : histogramMask 64 = (true,false) := by
  decide +kernel

theorem mask_77 : histogramMask 77 = (true,false) := by
  decide +kernel

theorem mask_89 : histogramMask 89 = (true,false) := by
  decide +kernel

theorem mask_111 : histogramMask 111 = (true,false) := by
  decide +kernel

theorem mask_133 : histogramMask 133 = (true,false) := by
  decide +kernel

theorem mask_172 : histogramMask 172 = (true,false) := by
  decide +kernel

theorem mask_177 : histogramMask 177 = (true,true) := by
  decide +kernel

theorem mask_200 : histogramMask 200 = (true,false) := by
  decide +kernel

theorem mask_223 : histogramMask 223 = (true,false) := by
  decide +kernel

theorem mask_260 : histogramMask 260 = (true,true) := by
  decide +kernel

theorem mask_289 : histogramMask 289 = (true,false) := by
  decide +kernel

theorem mask_295 : histogramMask 295 = (true,true) := by
  decide +kernel

theorem mask_340 : histogramMask 340 = (true,false) := by
  decide +kernel

theorem mask_344 : histogramMask 344 = (true,false) := by
  decide +kernel

theorem mask_348 : histogramMask 348 = (true,false) := by
  decide +kernel

theorem mask_392 : histogramMask 392 = (true,false) := by
  decide +kernel

theorem mask_440 : histogramMask 440 = (true,false) := by
  decide +kernel

theorem mask_485 : histogramMask 485 = (true,false) := by
  decide +kernel

theorem mask_516 : histogramMask 516 = (true,false) := by
  decide +kernel

theorem mask_529 : histogramMask 529 = (true,false) := by
  decide +kernel

theorem mask_556 : histogramMask 556 = (true,false) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
