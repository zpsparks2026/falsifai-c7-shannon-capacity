/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem tauMapped4Chunk0 : ([16204, 12864, 10219, 15643, 13358, 13425, 2385, 6494] : List BaseC7.Code).map histogramMask = [(false,true), (false,true), (false,true), (true,false), (false,true), (false,true), (false,true), (true,false)] := by
  simp only [List.map_cons, List.map_nil, mask_16204, mask_12864, mask_10219, mask_15643, mask_13358, mask_13425, mask_2385, mask_6494]

theorem tauMapped4 : ([16204, 12864, 10219, 15643, 13358, 13425, 2385, 6494] : List BaseC7.Code).map histogramMask = [(false,true), (false,true), (false,true), (true,false), (false,true), (false,true), (false,true), (true,false)] := by
  exact tauMapped4Chunk0

#print axioms tauMapped4
end FalsifaiC7.HistogramKernel
