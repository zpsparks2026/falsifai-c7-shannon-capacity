/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem sigmaMapped17Chunk0 : ([5848, 15910, 839, 13529, 3660, 15307, 15992, 13239, 13925, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13016, 13696, 11283] : List BaseC7.Code).map histogramMask = [(true,false), (false,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  simp only [List.map_cons, List.map_nil, mask_5848, mask_15910, mask_839, mask_13529, mask_3660, mask_15307, mask_15992, mask_13239, mask_13925, mask_6450, mask_16043, mask_14328, mask_1684, mask_1356, mask_2041, mask_15738, mask_13016, mask_13696, mask_11283]

theorem sigmaMapped17 : ([5848, 15910, 839, 13529, 3660, 15307, 15992, 13239, 13925, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13016, 13696, 11283] : List BaseC7.Code).map histogramMask = [(true,false), (false,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  exact sigmaMapped17Chunk0

#print axioms sigmaMapped17
end FalsifaiC7.HistogramKernel
