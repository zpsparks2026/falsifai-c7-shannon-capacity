/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem sigmaMapped6Chunk0 : ([15910, 15643, 6110, 16040, 12277, 4092, 13677, 13358] : List BaseC7.Code).map histogramMask = [(false,true), (true,false), (false,true), (false,true), (false,true), (true,false), (false,true), (false,true)] := by
  simp only [List.map_cons, List.map_nil, mask_15910, mask_15643, mask_6110, mask_16040, mask_12277, mask_4092, mask_13677, mask_13358]

theorem sigmaMapped6 : ([15910, 15643, 6110, 16040, 12277, 4092, 13677, 13358] : List BaseC7.Code).map histogramMask = [(false,true), (true,false), (false,true), (false,true), (false,true), (true,false), (false,true), (false,true)] := by
  exact sigmaMapped6Chunk0

#print axioms sigmaMapped6
end FalsifaiC7.HistogramKernel
