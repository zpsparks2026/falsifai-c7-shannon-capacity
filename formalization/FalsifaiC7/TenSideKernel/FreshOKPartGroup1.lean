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

theorem freshOKPart8 : addChunk8.all (fun p => !inCore p) = true := by
  unfold addChunk8
  decide +kernel

theorem freshOKPart9 : addChunk9.all (fun p => !inCore p) = true := by
  unfold addChunk9
  decide +kernel

theorem freshOKPart10 : addChunk10.all (fun p => !inCore p) = true := by
  unfold addChunk10
  decide +kernel

theorem freshOKPart11 : addChunk11.all (fun p => !inCore p) = true := by
  unfold addChunk11
  decide +kernel

theorem freshOKPart12 : addChunk12.all (fun p => !inCore p) = true := by
  unfold addChunk12
  decide +kernel

theorem freshOKPart13 : addChunk13.all (fun p => !inCore p) = true := by
  unfold addChunk13
  decide +kernel

theorem freshOKPart14 : addChunk14.all (fun p => !inCore p) = true := by
  unfold addChunk14
  decide +kernel

theorem freshOKPart15 : addChunk15.all (fun p => !inCore p) = true := by
  unfold addChunk15
  decide +kernel

end FalsifaiC7.TenSide
