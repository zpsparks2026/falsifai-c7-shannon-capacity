/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem sigmaMapped4Chunk0 : ([13364, 16040, 15643, 4092, 12277, 8505, 13425, 15910] : List BaseC7.Code).map histogramMask = [(false,true), (false,true), (true,false), (true,false), (false,true), (false,true), (false,true), (false,true)] := by
  simp only [List.map_cons, List.map_nil, mask_13364, mask_16040, mask_15643, mask_4092, mask_12277, mask_8505, mask_13425, mask_15910]

theorem sigmaMapped4 : ([13364, 16040, 15643, 4092, 12277, 8505, 13425, 15910] : List BaseC7.Code).map histogramMask = [(false,true), (false,true), (true,false), (true,false), (false,true), (false,true), (false,true), (false,true)] := by
  exact sigmaMapped4Chunk0

#print axioms sigmaMapped4
end FalsifaiC7.HistogramKernel
