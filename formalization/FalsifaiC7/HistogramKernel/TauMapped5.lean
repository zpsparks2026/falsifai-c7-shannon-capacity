/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem tauMapped5Chunk0 : ([2385, 4092, 12277, 13158, 13364, 13425, 15685, 16204] : List BaseC7.Code).map histogramMask = [(false,true), (true,false), (false,true), (false,true), (false,true), (false,true), (true,false), (false,true)] := by
  simp only [List.map_cons, List.map_nil, mask_2385, mask_4092, mask_12277, mask_13158, mask_13364, mask_13425, mask_15685, mask_16204]

theorem tauMapped5 : ([2385, 4092, 12277, 13158, 13364, 13425, 15685, 16204] : List BaseC7.Code).map histogramMask = [(false,true), (true,false), (false,true), (false,true), (false,true), (false,true), (true,false), (false,true)] := by
  exact tauMapped5Chunk0

#print axioms tauMapped5
end FalsifaiC7.HistogramKernel
