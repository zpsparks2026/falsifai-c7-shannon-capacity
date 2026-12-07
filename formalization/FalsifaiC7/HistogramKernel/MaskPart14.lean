/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_7960 : histogramMask 7960 = (true,false) := by
  decide +kernel

theorem mask_7973 : histogramMask 7973 = (true,false) := by
  decide +kernel

theorem mask_8004 : histogramMask 8004 = (true,false) := by
  decide +kernel

theorem mask_8007 : histogramMask 8007 = (false,true) := by
  decide +kernel

theorem mask_8048 : histogramMask 8048 = (true,true) := by
  decide +kernel

theorem mask_8069 : histogramMask 8069 = (true,false) := by
  decide +kernel

theorem mask_8092 : histogramMask 8092 = (true,false) := by
  decide +kernel

theorem mask_8096 : histogramMask 8096 = (true,false) := by
  decide +kernel

theorem mask_8136 : histogramMask 8136 = (true,false) := by
  decide +kernel

theorem mask_8187 : histogramMask 8187 = (true,false) := by
  decide +kernel

theorem mask_8220 : histogramMask 8220 = (true,false) := by
  decide +kernel

theorem mask_8240 : histogramMask 8240 = (true,false) := by
  decide +kernel

theorem mask_8280 : histogramMask 8280 = (true,true) := by
  decide +kernel

theorem mask_8287 : histogramMask 8287 = (true,false) := by
  decide +kernel

theorem mask_8317 : histogramMask 8317 = (true,true) := by
  decide +kernel

theorem mask_8356 : histogramMask 8356 = (true,true) := by
  decide +kernel

theorem mask_8361 : histogramMask 8361 = (true,true) := by
  decide +kernel

theorem mask_8400 : histogramMask 8400 = (true,true) := by
  decide +kernel

theorem mask_8425 : histogramMask 8425 = (true,false) := by
  decide +kernel

theorem mask_8444 : histogramMask 8444 = (true,false) := by
  decide +kernel

theorem mask_8452 : histogramMask 8452 = (true,false) := by
  decide +kernel

theorem mask_8465 : histogramMask 8465 = (true,false) := by
  decide +kernel

theorem mask_8492 : histogramMask 8492 = (true,false) := by
  decide +kernel

theorem mask_8505 : histogramMask 8505 = (false,true) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
