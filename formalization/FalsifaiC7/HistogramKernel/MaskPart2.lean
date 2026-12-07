/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.HistogramKernel.Data

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem mask_1147 : histogramMask 1147 = (true,true) := by
  decide +kernel

theorem mask_1152 : histogramMask 1152 = (true,false) := by
  decide +kernel

theorem mask_1165 : histogramMask 1165 = (true,false) := by
  decide +kernel

theorem mask_1184 : histogramMask 1184 = (true,true) := by
  decide +kernel

theorem mask_1192 : histogramMask 1192 = (false,true) := by
  decide +kernel

theorem mask_1228 : histogramMask 1228 = (true,false) := by
  decide +kernel

theorem mask_1232 : histogramMask 1232 = (true,false) := by
  decide +kernel

theorem mask_1321 : histogramMask 1321 = (true,true) := by
  decide +kernel

theorem mask_1323 : histogramMask 1323 = (true,false) := by
  decide +kernel

theorem mask_1356 : histogramMask 1356 = (true,true) := by
  decide +kernel

theorem mask_1392 : histogramMask 1392 = (true,true) := by
  decide +kernel

theorem mask_1409 : histogramMask 1409 = (true,false) := by
  decide +kernel

theorem mask_1429 : histogramMask 1429 = (true,false) := by
  decide +kernel

theorem mask_1433 : histogramMask 1433 = (true,false) := by
  decide +kernel

theorem mask_1473 : histogramMask 1473 = (true,false) := by
  decide +kernel

theorem mask_1562 : histogramMask 1562 = (true,false) := by
  decide +kernel

theorem mask_1566 : histogramMask 1566 = (true,true) := by
  decide +kernel

theorem mask_1589 : histogramMask 1589 = (false,true) := by
  decide +kernel

theorem mask_1609 : histogramMask 1609 = (false,true) := by
  decide +kernel

theorem mask_1610 : histogramMask 1610 = (true,true) := by
  decide +kernel

theorem mask_1654 : histogramMask 1654 = (true,false) := by
  decide +kernel

theorem mask_1680 : histogramMask 1680 = (true,false) := by
  decide +kernel

theorem mask_1684 : histogramMask 1684 = (true,true) := by
  decide +kernel

theorem mask_1700 : histogramMask 1700 = (false,true) := by
  decide +kernel

end FalsifaiC7.HistogramKernel
