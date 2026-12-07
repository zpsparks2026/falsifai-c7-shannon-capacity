/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem tauMapped3Chunk0 : ([1684, 2177, 1749, 2041, 1356, 1321, 2722, 2671, 2685, 5848, 6450, 11373, 10913, 14328, 13404, 13108, 14194, 13761, 13069, 13368, 13666, 16175, 15490, 16400, 15708, 15136] : List BaseC7.Code).map histogramMask = [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  simp only [List.map_cons, List.map_nil, mask_1684, mask_2177, mask_1749, mask_2041, mask_1356, mask_1321, mask_2722, mask_2671, mask_2685, mask_5848, mask_6450, mask_11373, mask_10913, mask_14328, mask_13404, mask_13108, mask_14194, mask_13761, mask_13069, mask_13368, mask_13666, mask_16175, mask_15490, mask_16400, mask_15708, mask_15136]

theorem tauMapped3 : ([1684, 2177, 1749, 2041, 1356, 1321, 2722, 2671, 2685, 5848, 6450, 11373, 10913, 14328, 13404, 13108, 14194, 13761, 13069, 13368, 13666, 16175, 15490, 16400, 15708, 15136] : List BaseC7.Code).map histogramMask = [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  exact tauMapped3Chunk0

#print axioms tauMapped3
end FalsifaiC7.HistogramKernel
