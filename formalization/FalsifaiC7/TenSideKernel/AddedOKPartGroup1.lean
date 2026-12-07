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

theorem addedOKPart8 : addChunk8.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk8 addsList
  decide +kernel

theorem addedOKPart9 : addChunk9.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk9 addsList
  decide +kernel

theorem addedOKPart10 : addChunk10.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk10 addsList
  decide +kernel

theorem addedOKPart11 : addChunk11.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk11 addsList
  decide +kernel

theorem addedOKPart12 : addChunk12.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk12 addsList
  decide +kernel

theorem addedOKPart13 : addChunk13.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk13 addsList
  decide +kernel

theorem addedOKPart14 : addChunk14.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk14 addsList
  decide +kernel

theorem addedOKPart15 : addChunk15.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk15 addsList
  decide +kernel

end FalsifaiC7.TenSide
