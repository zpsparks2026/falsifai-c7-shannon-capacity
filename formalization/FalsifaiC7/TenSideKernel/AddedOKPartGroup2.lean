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

theorem addedOKPart16 : addChunk16.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk16 addsList
  decide +kernel

theorem addedOKPart17 : addChunk17.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk17 addsList
  decide +kernel

theorem addedOKPart18 : addChunk18.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk18 addsList
  decide +kernel

theorem addedOKPart19 : addChunk19.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk19 addsList
  decide +kernel

theorem addedOKPart20 : addChunk20.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk20 addsList
  decide +kernel

theorem addedOKPart21 : addChunk21.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk21 addsList
  decide +kernel

theorem addedOKPart22 : addChunk22.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk22 addsList
  decide +kernel

theorem addedOKPart23 : addChunk23.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk23 addsList
  decide +kernel

end FalsifaiC7.TenSide
