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

theorem addedOKPart32 : addChunk32.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk32 addsList
  decide +kernel

theorem addedOKPart33 : addChunk33.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk33 addsList
  decide +kernel

end FalsifaiC7.TenSide
