/- Kernel candidate: exact literal image list, bounded mask joins. No supplied table accepted without the individual mask proofs. -/
import FalsifaiC7.HistogramKernel.All

namespace FalsifaiC7.HistogramKernel
open ShannonBounds ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

private theorem sigmaMapped14Chunk0 : ([1749, 15136, 13069, 13761, 13404, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16046, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 6494, 13368, 13011, 7511] : List BaseC7.Code).map histogramMask = [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (false,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true)] := by
  simp only [List.map_cons, List.map_nil, mask_1749, mask_15136, mask_13069, mask_13761, mask_13404, mask_15490, mask_16175, mask_11373, mask_2177, mask_14194, mask_6406, mask_10512, mask_15685, mask_15708, mask_16046, mask_13666, mask_10913, mask_10556, mask_11248, mask_7481, mask_6504, mask_6147, mask_6494, mask_13368, mask_13011, mask_7511]

theorem sigmaMapped14 : ([1749, 15136, 13069, 13761, 13404, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16046, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 6494, 13368, 13011, 7511] : List BaseC7.Code).map histogramMask = [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (false,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true)] := by
  exact sigmaMapped14Chunk0

#print axioms sigmaMapped14
end FalsifaiC7.HistogramKernel
