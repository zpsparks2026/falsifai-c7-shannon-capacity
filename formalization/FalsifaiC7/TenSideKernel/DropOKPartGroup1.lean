/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled integrated exchange candidate. -/
import FalsifaiC7.TenSideKernel.BasicData

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

-- Avoid normalization of huge concrete sets by a style-only linter.
set_option linter.constructorNameAsVariable false

theorem dropOKPart8 : dropChunk8.all inCore = true := by
  unfold dropChunk8
  decide +kernel

theorem dropOKPart9 : dropChunk9.all inCore = true := by
  unfold dropChunk9
  decide +kernel

theorem dropOKPart10 : dropChunk10.all inCore = true := by
  unfold dropChunk10
  decide +kernel

theorem dropOKPart11 : dropChunk11.all inCore = true := by
  unfold dropChunk11
  decide +kernel

theorem dropOKPart12 : dropChunk12.all inCore = true := by
  unfold dropChunk12
  decide +kernel

theorem dropOKPart13 : dropChunk13.all inCore = true := by
  unfold dropChunk13
  decide +kernel

theorem dropOKPart14 : dropChunk14.all inCore = true := by
  unfold dropChunk14
  decide +kernel

theorem dropOKPart15 : dropChunk15.all inCore = true := by
  unfold dropChunk15
  decide +kernel

end FalsifaiC7.TenSide
