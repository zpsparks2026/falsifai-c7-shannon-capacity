/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem tauMapped6Chunk0 : ([6494, 10219, 13677, 12864, 13358, 15643, 14733, 15910] : List BaseC7.Code).map histogramMask = [(true,false), (false,true), (false,true), (false,true), (false,true), (true,false), (false,true), (false,true)] := by
  simp only [List.map_cons, List.map_nil, mask_6494, mask_10219, mask_13677, mask_12864, mask_13358, mask_15643, mask_14733, mask_15910]

theorem tauMapped6 : ([6494, 10219, 13677, 12864, 13358, 15643, 14733, 15910] : List BaseC7.Code).map histogramMask = [(true,false), (false,true), (false,true), (false,true), (false,true), (true,false), (false,true), (false,true)] := by
  exact tauMapped6Chunk0

#print axioms tauMapped6
end FalsifaiC7.HistogramKernel
