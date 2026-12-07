/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem sigmaMapped5Chunk0 : ([13425, 16204, 15685, 16046, 10219, 8505, 6494, 13364] : List BaseC7.Code).map histogramMask = [(false,true), (false,true), (true,false), (false,true), (false,true), (false,true), (true,false), (false,true)] := by
  simp only [List.map_cons, List.map_nil, mask_13425, mask_16204, mask_15685, mask_16046, mask_10219, mask_8505, mask_6494, mask_13364]

theorem sigmaMapped5 : ([13425, 16204, 15685, 16046, 10219, 8505, 6494, 13364] : List BaseC7.Code).map histogramMask = [(false,true), (false,true), (true,false), (false,true), (false,true), (false,true), (true,false), (false,true)] := by
  exact sigmaMapped5Chunk0

#print axioms sigmaMapped5
end FalsifaiC7.HistogramKernel
