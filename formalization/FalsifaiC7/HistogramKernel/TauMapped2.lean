/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem tauMapped2Chunk0 : ([839, 7511, 8601, 7481, 11283, 10556, 10512, 10079, 10077, 13529, 13011, 13016, 15307, 16043, 15992, 14874, 15953, 15664, 15083] : List BaseC7.Code).map histogramMask = [(true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  simp only [List.map_cons, List.map_nil, mask_839, mask_7511, mask_8601, mask_7481, mask_11283, mask_10556, mask_10512, mask_10079, mask_10077, mask_13529, mask_13011, mask_13016, mask_15307, mask_16043, mask_15992, mask_14874, mask_15953, mask_15664, mask_15083]

theorem tauMapped2 : ([839, 7511, 8601, 7481, 11283, 10556, 10512, 10079, 10077, 13529, 13011, 13016, 15307, 16043, 15992, 14874, 15953, 15664, 15083] : List BaseC7.Code).map histogramMask = [(true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  exact tauMapped2Chunk0

#print axioms tauMapped2
end FalsifaiC7.HistogramKernel
