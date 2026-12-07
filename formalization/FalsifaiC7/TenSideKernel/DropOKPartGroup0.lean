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

theorem dropOKPart0 : dropChunk0.all inCore = true := by
  unfold dropChunk0
  decide +kernel

theorem dropOKPart1 : dropChunk1.all inCore = true := by
  unfold dropChunk1
  decide +kernel

theorem dropOKPart2 : dropChunk2.all inCore = true := by
  unfold dropChunk2
  decide +kernel

theorem dropOKPart3 : dropChunk3.all inCore = true := by
  unfold dropChunk3
  decide +kernel

theorem dropOKPart4 : dropChunk4.all inCore = true := by
  unfold dropChunk4
  decide +kernel

theorem dropOKPart5 : dropChunk5.all inCore = true := by
  unfold dropChunk5
  decide +kernel

theorem dropOKPart6 : dropChunk6.all inCore = true := by
  unfold dropChunk6
  decide +kernel

theorem dropOKPart7 : dropChunk7.all inCore = true := by
  unfold dropChunk7
  decide +kernel

end FalsifaiC7.TenSide
