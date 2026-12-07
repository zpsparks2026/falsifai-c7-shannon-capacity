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

theorem addedOKPart24 : addChunk24.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk24 addsList
  decide +kernel

theorem addedOKPart25 : addChunk25.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk25 addsList
  decide +kernel

theorem addedOKPart26 : addChunk26.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk26 addsList
  decide +kernel

theorem addedOKPart27 : addChunk27.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk27 addsList
  decide +kernel

theorem addedOKPart28 : addChunk28.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk28 addsList
  decide +kernel

theorem addedOKPart29 : addChunk29.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk29 addsList
  decide +kernel

theorem addedOKPart30 : addChunk30.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk30 addsList
  decide +kernel

theorem addedOKPart31 : addChunk31.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk31 addsList
  decide +kernel

end FalsifaiC7.TenSide
