/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Candidate: uncompiled; exact original obligations retained. -/
import FalsifaiC7.TenSideKernel.FibreChunk0
import FalsifaiC7.TenSideKernel.FibreChunk1
import FalsifaiC7.TenSideKernel.FibreChunk2
import FalsifaiC7.TenSideKernel.FibreChunk3
import FalsifaiC7.TenSideKernel.FibreChunk4
import FalsifaiC7.TenSideKernel.FibreChunk5
import FalsifaiC7.TenSideKernel.FibreChunk6
import FalsifaiC7.TenSideKernel.FibreChunk7
import FalsifaiC7.TenSideKernel.FibreChunk8
import FalsifaiC7.TenSideKernel.FibreChunk9
import FalsifaiC7.TenSideKernel.FibreChunk10
import FalsifaiC7.TenSideKernel.FibreChunk11
import FalsifaiC7.TenSideKernel.FibreChunk12
import FalsifaiC7.TenSideKernel.FibreChunk13
import FalsifaiC7.TenSideKernel.FibreChunk14
import FalsifaiC7.TenSideKernel.FibreChunk15
import FalsifaiC7.TenSideKernel.FibreChunk16

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

theorem allFibresOK : addsList.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  exact addAll fibreChunkOK0 fibreChunkOK1 fibreChunkOK2 fibreChunkOK3 fibreChunkOK4 fibreChunkOK5 fibreChunkOK6 fibreChunkOK7 fibreChunkOK8 fibreChunkOK9 fibreChunkOK10 fibreChunkOK11 fibreChunkOK12 fibreChunkOK13 fibreChunkOK14 fibreChunkOK15 fibreChunkOK16 fibreChunkOK17 fibreChunkOK18 fibreChunkOK19 fibreChunkOK20 fibreChunkOK21 fibreChunkOK22 fibreChunkOK23 fibreChunkOK24 fibreChunkOK25 fibreChunkOK26 fibreChunkOK27 fibreChunkOK28 fibreChunkOK29 fibreChunkOK30 fibreChunkOK31 fibreChunkOK32 fibreChunkOK33

#print axioms allFibresOK

end FalsifaiC7.TenSide
