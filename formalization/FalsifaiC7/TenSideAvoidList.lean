/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled integrated exchange candidate. -/
import FalsifaiC7.TenSideKernel.AvoidMasks
import FalsifaiC7.TenSideKernel.DropAvoidGroup0
import FalsifaiC7.TenSideKernel.DropAvoidGroup1
import FalsifaiC7.TenSideKernel.DropAvoidGroup2
import FalsifaiC7.TenSideKernel.DropAvoidGroup3
import FalsifaiC7.TenSideKernel.DropAvoidGroup4
import FalsifaiC7.TenSideKernel.AddAvoidGroup0
import FalsifaiC7.TenSideKernel.AddAvoidGroup1
import FalsifaiC7.TenSideKernel.AddAvoidGroup2
import FalsifaiC7.TenSideKernel.AddAvoidGroup3
import FalsifaiC7.TenSideKernel.AddAvoidGroup4
import FalsifaiC7.TenSideKernel.AddAvoidGroup5
import FalsifaiC7.TenSideKernel.AddAvoidGroup6
import FalsifaiC7.TenSideKernel.AddAvoidGroup7
import FalsifaiC7.TenSideKernel.AddAvoidGroup8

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

theorem dropFarCardChecked : (far G10 drops evenPair).card = 120 := by
  rw [drops, farListCard dropsList dropsListNodup, dropChunksEq] <;>
    simp only [List.filter_append, List.length_append, dropChunk0AvoidCard, dropChunk1AvoidCard, dropChunk2AvoidCard, dropChunk3AvoidCard, dropChunk4AvoidCard, dropChunk5AvoidCard, dropChunk6AvoidCard, dropChunk7AvoidCard, dropChunk8AvoidCard, dropChunk9AvoidCard, dropChunk10AvoidCard, dropChunk11AvoidCard, dropChunk12AvoidCard, dropChunk13AvoidCard, dropChunk14AvoidCard, dropChunk15AvoidCard, dropChunk16AvoidCard] <;> decide

#print axioms dropFarCardChecked

theorem addFarCardChecked : (far G10 adds evenPair).card = 152 := by
  rw [adds, farListCard addsList addsListNodup, addChunksEq] <;>
    simp only [List.filter_append, List.length_append, addChunk0AvoidCard, addChunk1AvoidCard, addChunk2AvoidCard, addChunk3AvoidCard, addChunk4AvoidCard, addChunk5AvoidCard, addChunk6AvoidCard, addChunk7AvoidCard, addChunk8AvoidCard, addChunk9AvoidCard, addChunk10AvoidCard, addChunk11AvoidCard, addChunk12AvoidCard, addChunk13AvoidCard, addChunk14AvoidCard, addChunk15AvoidCard, addChunk16AvoidCard, addChunk17AvoidCard, addChunk18AvoidCard, addChunk19AvoidCard, addChunk20AvoidCard, addChunk21AvoidCard, addChunk22AvoidCard, addChunk23AvoidCard, addChunk24AvoidCard, addChunk25AvoidCard, addChunk26AvoidCard, addChunk27AvoidCard, addChunk28AvoidCard, addChunk29AvoidCard, addChunk30AvoidCard, addChunk31AvoidCard, addChunk32AvoidCard, addChunk33AvoidCard] <;> decide

#print axioms addFarCardChecked

end FalsifaiC7.TenSide
