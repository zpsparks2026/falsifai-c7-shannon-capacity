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

theorem addedOKPart0 : addChunk0.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk0 addsList
  decide +kernel

theorem addedOKPart1 : addChunk1.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk1 addsList
  decide +kernel

theorem addedOKPart2 : addChunk2.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk2 addsList
  decide +kernel

theorem addedOKPart3 : addChunk3.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk3 addsList
  decide +kernel

theorem addedOKPart4 : addChunk4.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk4 addsList
  decide +kernel

theorem addedOKPart5 : addChunk5.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk5 addsList
  decide +kernel

theorem addedOKPart6 : addChunk6.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk6 addsList
  decide +kernel

theorem addedOKPart7 : addChunk7.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  unfold addChunk7 addsList
  decide +kernel

end FalsifaiC7.TenSide
