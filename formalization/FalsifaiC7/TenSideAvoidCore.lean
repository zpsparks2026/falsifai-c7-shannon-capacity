import FalsifaiC7.TenSideExchange
import FalsifaiC7.HistogramKernel.TauMapped0
import FalsifaiC7.HistogramKernel.TauMapped1
import FalsifaiC7.HistogramKernel.TauMapped2
import FalsifaiC7.HistogramKernel.TauMapped3
import FalsifaiC7.HistogramKernel.TauMapped4
import FalsifaiC7.HistogramKernel.TauMapped5
import FalsifaiC7.HistogramKernel.TauMapped6

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7 FalsifaiC7.HistogramKernel
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8000
-- Style-only linter; do not normalize large finite sets for variable names.
set_option linter.constructorNameAsVariable false

def evenPair : Finset Point := evenProduct evenBase oddBase evenBase oddBase

def avoidPair (p : Point) : Bool :=
  !((hit G5 evenBase p.1 && hit G5 evenBase p.2) ||
    (hit G5 oddBase p.1 && hit G5 oddBase p.2))

theorem farPair (S : Finset Point) : far G10 S evenPair = S.filter (fun p => avoidPair p = true) := by
  ext p
  have hnot (b : Bool) : ((!b) = true) ↔ b = false := by cases b <;> decide
  simp only [far,evenPair,evenProduct,hitUnion,hitProduct,avoidPair,Finset.mem_filter,hnot]

def tHist (i : Fin 21) : Counts :=
  Counts.ofProfile (profile (tSet i) (graphMask G5 evenBase oddBase))

def tExpected : Fin 7 → Counts :=
  ![⟨0,320,39,0⟩,⟨0,206,0,116⟩,⟨0,2,0,17⟩,⟨0,2,0,24⟩,
    ⟨0,2,6,0⟩,⟨0,2,6,0⟩,⟨0,2,6,0⟩]

private theorem tauImageList0 : (factorLists 0).map tau = [836, 344, 200, 2109, 1960, 1965, 1473, 1323, 796, 596, 647, 111, 2069, 1869, 1433, 1232, 700, 556, 64, 2323, 2321, 1829, 1680, 1192, 1003, 952, 516, 24, 2232, 1789, 1589, 1152, 912, 720, 77, 2334, 1842, 1700, 1016, 972, 529, 37, 2294, 1802, 1609, 1165, 925, 440, 289, 340, 2198, 1762, 1562, 1076, 3288, 2796, 2603, 4561, 4412, 3925, 3432, 3192, 2756, 2556, 4472, 4321, 3829, 3684, 3735, 3152, 3008, 2516, 4768, 4281, 3789, 3644, 3112, 2912, 2476, 4677, 4192, 4041, 3555, 3165, 3021, 2529, 4781, 4294, 3802, 3658, 3125, 2932, 2489, 4690, 4254, 4054, 4105, 3568, 3377, 2885, 2743, 4650, 4158, 4014, 3521, 5684, 5248, 5048, 5099, 6964, 6521, 6321, 5884, 5644, 5152, 5008, 6917, 6775, 6773, 6281, 6138, 5604, 5455, 5404, 4968, 6877, 6684, 6241, 6047, 5515, 5364, 4872, 7180, 7129, 6637, 6000, 5617, 5468, 5424, 4981, 6890, 6746, 6254, 5528, 5377, 4892, 7142, 7193, 6650, 6214, 6013, 5824, 5337, 4845, 7102, 6610, 6466, 5973, 8136, 8187, 7644, 7208, 9409, 8924, 8773, 8287, 8096, 7604, 7460, 9369, 9220, 8733, 8240, 8007, 7564, 7364, 9329, 9129, 8492, 8543, 7960, 7816, 7324, 9576, 9089, 8596, 8452, 8069, 7577, 7384, 9342, 9142, 8706, 8556, 8505, 7973, 7829, 7337, 9596, 9102, 8610, 8465, 7933, 7789, 7297, 9505, 9062, 8913, 8862, 8425, 10590, 10096, 9604, 11861, 11369, 11225, 10732, 10499, 10056, 9907, 9856, 11821, 11329, 11185, 10692, 10452, 9967, 9816, 11725, 11632, 11581, 11088, 10652, 10412, 10263, 9776, 11685, 11541, 11048, 10904, 10465, 10029, 9829, 11745, 11594, 11645, 11102, 10665, 10425, 10276, 10281, 9789, 11698, 11554, 11062, 10917, 10385, 10185, 9749, 11950, 12001, 11465, 11022, 10828, 12692, 12548, 12646, 12056, 14313, 13821, 13672, 13184, 12944, 12459, 14217, 13781, 13581, 13144, 12904, 13002, 12412, 12023, 12268, 14177, 14028, 13541, 13048, 12179, 13937, 13794, 13300, 12917, 12425, 12281, 14190, 14048, 13554, 13068, 12877, 12385, 12241, 14150, 13957, 13514, 13320, 12788, 12637, 12145, 14110, 13910, 13273, 15191, 15049, 14555, 16464, 16320, 15828, 15683, 15151, 14958, 14515, 16767, 16280, 15788, 15111, 14911, 14426, 16676, 16184, 16091, 16040, 15547, 15363, 14871, 14722, 16636, 16144, 16000, 15507, 15267, 15124, 14631, 14488, 16104, 15376, 14884, 14735, 16649, 16157, 16402, 16013, 15520, 15287, 14844, 14644, 16609, 16460, 15924, 15480] := by
  decide +kernel

private theorem tauMasks0 : (factorLists 0).map (fun x => histogramMask (tau x)) =
    [(true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (false,true), (true,false), (false,true), (true,false), (true,false), (false,true), (true,false), (false,true), (false,true), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (false,true), (true,false), (false,true), (true,false), (false,true), (true,false), (true,false), (false,true), (false,true), (true,false), (false,true), (false,true), (true,false), (false,true), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false)] := by
  calc
    _ = ((factorLists 0).map tau).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([836, 344, 200, 2109, 1960, 1965, 1473, 1323, 796, 596, 647, 111, 2069, 1869, 1433, 1232, 700, 556, 64, 2323, 2321, 1829, 1680, 1192, 1003, 952, 516, 24, 2232, 1789, 1589, 1152, 912, 720, 77, 2334, 1842, 1700, 1016, 972, 529, 37, 2294, 1802, 1609, 1165, 925, 440, 289, 340, 2198, 1762, 1562, 1076, 3288, 2796, 2603, 4561, 4412, 3925, 3432, 3192, 2756, 2556, 4472, 4321, 3829, 3684, 3735, 3152, 3008, 2516, 4768, 4281, 3789, 3644, 3112, 2912, 2476, 4677, 4192, 4041, 3555, 3165, 3021, 2529, 4781, 4294, 3802, 3658, 3125, 2932, 2489, 4690, 4254, 4054, 4105, 3568, 3377, 2885, 2743, 4650, 4158, 4014, 3521, 5684, 5248, 5048, 5099, 6964, 6521, 6321, 5884, 5644, 5152, 5008, 6917, 6775, 6773, 6281, 6138, 5604, 5455, 5404, 4968, 6877, 6684, 6241, 6047, 5515, 5364, 4872, 7180, 7129, 6637, 6000, 5617, 5468, 5424, 4981, 6890, 6746, 6254, 5528, 5377, 4892, 7142, 7193, 6650, 6214, 6013, 5824, 5337, 4845, 7102, 6610, 6466, 5973, 8136, 8187, 7644, 7208, 9409, 8924, 8773, 8287, 8096, 7604, 7460, 9369, 9220, 8733, 8240, 8007, 7564, 7364, 9329, 9129, 8492, 8543, 7960, 7816, 7324, 9576, 9089, 8596, 8452, 8069, 7577, 7384, 9342, 9142, 8706, 8556, 8505, 7973, 7829, 7337, 9596, 9102, 8610, 8465, 7933, 7789, 7297, 9505, 9062, 8913, 8862, 8425, 10590, 10096, 9604, 11861, 11369, 11225, 10732, 10499, 10056, 9907, 9856, 11821, 11329, 11185, 10692, 10452, 9967, 9816, 11725, 11632, 11581, 11088, 10652, 10412, 10263, 9776, 11685, 11541, 11048, 10904, 10465, 10029, 9829, 11745, 11594, 11645, 11102, 10665, 10425, 10276, 10281, 9789, 11698, 11554, 11062, 10917, 10385, 10185, 9749, 11950, 12001, 11465, 11022, 10828, 12692, 12548, 12646, 12056, 14313, 13821, 13672, 13184, 12944, 12459, 14217, 13781, 13581, 13144, 12904, 13002, 12412, 12023, 12268, 14177, 14028, 13541, 13048, 12179, 13937, 13794, 13300, 12917, 12425, 12281, 14190, 14048, 13554, 13068, 12877, 12385, 12241, 14150, 13957, 13514, 13320, 12788, 12637, 12145, 14110, 13910, 13273, 15191, 15049, 14555, 16464, 16320, 15828, 15683, 15151, 14958, 14515, 16767, 16280, 15788, 15111, 14911, 14426, 16676, 16184, 16091, 16040, 15547, 15363, 14871, 14722, 16636, 16144, 16000, 15507, 15267, 15124, 14631, 14488, 16104, 15376, 14884, 14735, 16649, 16157, 16402, 16013, 15520, 15287, 14844, 14644, 16609, 16460, 15924, 15480] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) tauImageList0
    _ = _ := tauMapped0

private theorem tauImageList1 : (factorLists 1).map tau = [788, 392, 348, 295, 1913, 1473, 1228, 744, 647, 2316, 2265, 1869, 1429, 1184, 700, 999, 260, 2221, 1832, 1781, 1392, 1147, 1096, 955, 223, 172, 1737, 1052, 617, 177, 2138, 1057, 969, 580, 529, 133, 89, 2094, 1409, 1654, 925, 485, 45, 2400, 2006, 1610, 1708, 1566, 2995, 2944, 2548, 2504, 4509, 4412, 3727, 3340, 2900, 2460, 4472, 4764, 4025, 3981, 3303, 3252, 2856, 2812, 2416, 4377, 3937, 3208, 2768, 4333, 4338, 3893, 3648, 3213, 3169, 2773, 4734, 4294, 3905, 3854, 3660, 3609, 3125, 3079, 4690, 4646, 4250, 3565, 3424, 2641, 4602, 4213, 4162, 3521, 3477, 5540, 5151, 5443, 7105, 7061, 6665, 6225, 5980, 5496, 5056, 7017, 6628, 6577, 6181, 6480, 5936, 5892, 5802, 5751, 5012, 4968, 6973, 6533, 5364, 4924, 6936, 6885, 6832, 6147, 5765, 5369, 5325, 4929, 6890, 5721, 5281, 4892, 4841, 7189, 6802, 6406, 6504, 5677, 5633, 5237, 5140, 6758, 6369, 6318, 6124, 6073, 8136, 7696, 7307, 7256, 9261, 9560, 8821, 8092, 8048, 7652, 7212, 9173, 8784, 8733, 8004, 7615, 7564, 9525, 9129, 8689, 8444, 7960, 7863, 9481, 9092, 9041, 8645, 8400, 8356, 7923, 7921, 9486, 9046, 8606, 8361, 8220, 7437, 9449, 9398, 9002, 8958, 8317, 7833, 7789, 7393, 9354, 9257, 8280, 8572, 10292, 9852, 11864, 11813, 11417, 10977, 10732, 10591, 10204, 9808, 11769, 11329, 10695, 10644, 10889, 10160, 9771, 9720, 11725, 11681, 11628, 10943, 10116, 9676, 11980, 11248, 11197, 10517, 9632, 9637, 11642, 11202, 10473, 10033, 9936, 11605, 11554, 11158, 11114, 10869, 10436, 10385, 9989, 10288, 11950, 11510, 11070, 10825, 12887, 12448, 12008, 14363, 13969, 13573, 12800, 12404, 12360, 12307, 13925, 13485, 13239, 12756, 12659, 14277, 13881, 13837, 13441, 13195, 12712, 12272, 14233, 13793, 13696, 12233, 14238, 13798, 13113, 12629, 12585, 12189, 14150, 14053, 12981, 12541, 12145, 12101, 14106, 15386, 14999, 14603, 16564, 16124, 15439, 14955, 14566, 14515, 16520, 16423, 15738, 15351, 14911, 14471, 16483, 16775, 15263, 14823, 14427, 16388, 15948, 15268, 14828, 14731, 16349, 15231, 15180, 14784, 16745, 16305, 15866, 15620, 14696, 16708, 16657, 16261, 15576] := by
  decide +kernel

private theorem tauMasks1 : (factorLists 1).map (fun x => histogramMask (tau x)) =
    [(true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false)] := by
  calc
    _ = ((factorLists 1).map tau).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([788, 392, 348, 295, 1913, 1473, 1228, 744, 647, 2316, 2265, 1869, 1429, 1184, 700, 999, 260, 2221, 1832, 1781, 1392, 1147, 1096, 955, 223, 172, 1737, 1052, 617, 177, 2138, 1057, 969, 580, 529, 133, 89, 2094, 1409, 1654, 925, 485, 45, 2400, 2006, 1610, 1708, 1566, 2995, 2944, 2548, 2504, 4509, 4412, 3727, 3340, 2900, 2460, 4472, 4764, 4025, 3981, 3303, 3252, 2856, 2812, 2416, 4377, 3937, 3208, 2768, 4333, 4338, 3893, 3648, 3213, 3169, 2773, 4734, 4294, 3905, 3854, 3660, 3609, 3125, 3079, 4690, 4646, 4250, 3565, 3424, 2641, 4602, 4213, 4162, 3521, 3477, 5540, 5151, 5443, 7105, 7061, 6665, 6225, 5980, 5496, 5056, 7017, 6628, 6577, 6181, 6480, 5936, 5892, 5802, 5751, 5012, 4968, 6973, 6533, 5364, 4924, 6936, 6885, 6832, 6147, 5765, 5369, 5325, 4929, 6890, 5721, 5281, 4892, 4841, 7189, 6802, 6406, 6504, 5677, 5633, 5237, 5140, 6758, 6369, 6318, 6124, 6073, 8136, 7696, 7307, 7256, 9261, 9560, 8821, 8092, 8048, 7652, 7212, 9173, 8784, 8733, 8004, 7615, 7564, 9525, 9129, 8689, 8444, 7960, 7863, 9481, 9092, 9041, 8645, 8400, 8356, 7923, 7921, 9486, 9046, 8606, 8361, 8220, 7437, 9449, 9398, 9002, 8958, 8317, 7833, 7789, 7393, 9354, 9257, 8280, 8572, 10292, 9852, 11864, 11813, 11417, 10977, 10732, 10591, 10204, 9808, 11769, 11329, 10695, 10644, 10889, 10160, 9771, 9720, 11725, 11681, 11628, 10943, 10116, 9676, 11980, 11248, 11197, 10517, 9632, 9637, 11642, 11202, 10473, 10033, 9936, 11605, 11554, 11158, 11114, 10869, 10436, 10385, 9989, 10288, 11950, 11510, 11070, 10825, 12887, 12448, 12008, 14363, 13969, 13573, 12800, 12404, 12360, 12307, 13925, 13485, 13239, 12756, 12659, 14277, 13881, 13837, 13441, 13195, 12712, 12272, 14233, 13793, 13696, 12233, 14238, 13798, 13113, 12629, 12585, 12189, 14150, 14053, 12981, 12541, 12145, 12101, 14106, 15386, 14999, 14603, 16564, 16124, 15439, 14955, 14566, 14515, 16520, 16423, 15738, 15351, 14911, 14471, 16483, 16775, 15263, 14823, 14427, 16388, 15948, 15268, 14828, 14731, 16349, 15231, 15180, 14784, 16745, 16305, 15866, 15620, 14696, 16708, 16657, 16261, 15576] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) tauImageList1
    _ = _ := tauMapped1

private theorem tauImageList2 : (factorLists 2).map tau = [839, 7511, 8601, 7481, 11283, 10556, 10512, 10079, 10077, 13529, 13011, 13016, 15307, 16043, 15992, 14874, 15953, 15664, 15083] := by
  decide +kernel

private theorem tauMasks2 : (factorLists 2).map (fun x => histogramMask (tau x)) =
    [(true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 2).map tau).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([839, 7511, 8601, 7481, 11283, 10556, 10512, 10079, 10077, 13529, 13011, 13016, 15307, 16043, 15992, 14874, 15953, 15664, 15083] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) tauImageList2
    _ = _ := tauMapped2

private theorem tauImageList3 : (factorLists 3).map tau = [1684, 2177, 1749, 2041, 1356, 1321, 2722, 2671, 2685, 5848, 6450, 11373, 10913, 14328, 13404, 13108, 14194, 13761, 13069, 13368, 13666, 16175, 15490, 16400, 15708, 15136] := by
  decide +kernel

private theorem tauMasks3 : (factorLists 3).map (fun x => histogramMask (tau x)) =
    [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 3).map tau).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([1684, 2177, 1749, 2041, 1356, 1321, 2722, 2671, 2685, 5848, 6450, 11373, 10913, 14328, 13404, 13108, 14194, 13761, 13069, 13368, 13666, 16175, 15490, 16400, 15708, 15136] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) tauImageList3
    _ = _ := tauMapped3

private theorem tauImageList4 : (factorLists 4).map tau = [16204, 12864, 10219, 15643, 13358, 13425, 2385, 6494] := by
  decide +kernel

private theorem tauMasks4 : (factorLists 4).map (fun x => histogramMask (tau x)) =
    [(false,true), (false,true), (false,true), (true,false), (false,true), (false,true), (false,true), (true,false)] := by
  calc
    _ = ((factorLists 4).map tau).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([16204, 12864, 10219, 15643, 13358, 13425, 2385, 6494] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) tauImageList4
    _ = _ := tauMapped4

private theorem tauImageList5 : (factorLists 5).map tau = [2385, 4092, 12277, 13158, 13364, 13425, 15685, 16204] := by
  decide +kernel

private theorem tauMasks5 : (factorLists 5).map (fun x => histogramMask (tau x)) =
    [(false,true), (true,false), (false,true), (false,true), (false,true), (false,true), (true,false), (false,true)] := by
  calc
    _ = ((factorLists 5).map tau).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([2385, 4092, 12277, 13158, 13364, 13425, 15685, 16204] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) tauImageList5
    _ = _ := tauMapped5

private theorem tauImageList6 : (factorLists 6).map tau = [6494, 10219, 13677, 12864, 13358, 15643, 14733, 15910] := by
  decide +kernel

private theorem tauMasks6 : (factorLists 6).map (fun x => histogramMask (tau x)) =
    [(true,false), (false,true), (false,true), (false,true), (false,true), (true,false), (false,true), (false,true)] := by
  calc
    _ = ((factorLists 6).map tau).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([6494, 10219, 13677, 12864, 13358, 15643, 14733, 15910] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) tauImageList6
    _ = _ := tauMapped6

theorem tHistMatches : ∀ i : Fin 7, tHist ⟨i.val,by omega⟩ = tExpected i := by
  intro i
  fin_cases i
  · change Counts.ofProfile (profile ((factorSet 0).image tau)
        (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3))) = tExpected 0
    refine (congrArg Counts.ofProfile (funext (profileMapViaMasks tau tauInjective 0))).trans ?_
    refine (congrArg (fun xs : List Mask => Counts.ofProfile
      (fun m => (xs.filter (fun z => decide (z = m))).length)) tauMasks0).trans ?_
    decide +kernel
  · change Counts.ofProfile (profile ((factorSet 1).image tau)
        (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3))) = tExpected 1
    refine (congrArg Counts.ofProfile (funext (profileMapViaMasks tau tauInjective 1))).trans ?_
    refine (congrArg (fun xs : List Mask => Counts.ofProfile
      (fun m => (xs.filter (fun z => decide (z = m))).length)) tauMasks1).trans ?_
    decide +kernel
  · change Counts.ofProfile (profile ((factorSet 2).image tau)
        (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3))) = tExpected 2
    refine (congrArg Counts.ofProfile (funext (profileMapViaMasks tau tauInjective 2))).trans ?_
    refine (congrArg (fun xs : List Mask => Counts.ofProfile
      (fun m => (xs.filter (fun z => decide (z = m))).length)) tauMasks2).trans ?_
    decide +kernel
  · change Counts.ofProfile (profile ((factorSet 3).image tau)
        (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3))) = tExpected 3
    refine (congrArg Counts.ofProfile (funext (profileMapViaMasks tau tauInjective 3))).trans ?_
    refine (congrArg (fun xs : List Mask => Counts.ofProfile
      (fun m => (xs.filter (fun z => decide (z = m))).length)) tauMasks3).trans ?_
    decide +kernel
  · change Counts.ofProfile (profile ((factorSet 4).image tau)
        (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3))) = tExpected 4
    refine (congrArg Counts.ofProfile (funext (profileMapViaMasks tau tauInjective 4))).trans ?_
    refine (congrArg (fun xs : List Mask => Counts.ofProfile
      (fun m => (xs.filter (fun z => decide (z = m))).length)) tauMasks4).trans ?_
    decide +kernel
  · change Counts.ofProfile (profile ((factorSet 5).image tau)
        (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3))) = tExpected 5
    refine (congrArg Counts.ofProfile (funext (profileMapViaMasks tau tauInjective 5))).trans ?_
    refine (congrArg (fun xs : List Mask => Counts.ofProfile
      (fun m => (xs.filter (fun z => decide (z = m))).length)) tauMasks5).trans ?_
    decide +kernel
  · change Counts.ofProfile (profile ((factorSet 6).image tau)
        (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3))) = tExpected 6
    refine (congrArg Counts.ofProfile (funext (profileMapViaMasks tau tauInjective 6))).trans ?_
    refine (congrArg (fun xs : List Mask => Counts.ofProfile
      (fun m => (xs.filter (fun z => decide (z = m))).length)) tauMasks6).trans ?_
    decide +kernel


/-- Exact rectangle avoidance follows from the already verified four-state
    convolution, with all graph and set data abstract during elaboration. -/
theorem productFarCard {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S E O : Finset V) (T E' O' : Finset W) :
    (far (strongProd G H) (S ×ˢ T) (evenProduct E O E' O')).card =
      ((Counts.ofProfile (profile S (graphMask G E O))).mul
        (Counts.ofProfile (profile T (graphMask H E' O')))).avoid := by
  change ((S ×ˢ T).filter (fun x => (graphMask (strongProd G H)
    (evenProduct E O E' O') (oddProduct E O E' O') x).1 = false)).card = _
  rw [cardAvoidEven]
  let a := Counts.ofProfile (profile S (graphMask G E O))
  let b := Counts.ofProfile (profile T (graphMask H E' O'))
  change _ = (a.mul b).get (false,false) + (a.mul b).get (false,true)
  have ha : a.get = profile S (graphMask G E O) :=
    funext (Counts.get_ofProfile _)
  have hb : b.get = profile T (graphMask H E' O') :=
    funext (Counts.get_ofProfile _)
  rw [graphProfileProduct,graphProfileProduct,Counts.get_mul,Counts.get_mul,ha,hb]

theorem rectFarCard (i : Fin 7) : (far G10 (rect i) evenPair).card =
    ((tHist (rectLabels i).1).mul (tHist (rectLabels i).2)).avoid :=
  productFarCard G5 G5 (tSet (rectLabels i).1) evenBase oddBase
    (tSet (rectLabels i).2) evenBase oddBase

theorem coreFarCard : (far G10 core evenPair).card = 27480 := by
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∀ j ∈ (Finset.univ : Finset (Fin 7)), i ≠ j →
      Disjoint (far G10 (rect i) evenPair) (far G10 (rect j) evenPair) := by
    intro i _ j _ hn
    rw [Finset.disjoint_left]
    intro p hp hq
    exact rectSep i j hn p (Finset.mem_filter.mp hp).1 p (Finset.mem_filter.mp hq).1 (Or.inl rfl)
  change (((Finset.univ : Finset (Fin 7)).biUnion rect).filter
    (fun x => hit G10 evenPair x = false)).card = _
  rw [Finset.filter_biUnion]
  change ((Finset.univ : Finset (Fin 7)).biUnion (fun i => far G10 (rect i) evenPair)).card = _
  rw [Finset.card_biUnion hd]
  have h : (∑ i : Fin 7, (far G10 (rect i) evenPair).card) =
      ∑ i : Fin 7, ((tHist (rectLabels i).1).mul (tHist (rectLabels i).2)).avoid :=
    Finset.sum_congr rfl (fun i _ => rectFarCard i)
  rw [h]
  have hh : ∀ i : Fin 7, ((tHist (rectLabels i).1).mul (tHist (rectLabels i).2)).avoid =
      (![24960,12,12,12,12,1236,1236] : Fin 7 → Nat) i := by
    intro i
    fin_cases i
    · change ((tHist 0).mul (tHist 0)).avoid = 24960
      simp only [show tHist 0 = tExpected 0 from tHistMatches 0]
      decide
    · change ((tHist 5).mul (tHist 3)).avoid = 12
      simp only [show tHist 5 = tExpected 5 from tHistMatches 5, show tHist 3 = tExpected 3 from tHistMatches 3]
      decide
    · change ((tHist 6).mul (tHist 2)).avoid = 12
      simp only [show tHist 6 = tExpected 6 from tHistMatches 6, show tHist 2 = tExpected 2 from tHistMatches 2]
      decide
    · change ((tHist 3).mul (tHist 6)).avoid = 12
      simp only [show tHist 3 = tExpected 3 from tHistMatches 3, show tHist 6 = tExpected 6 from tHistMatches 6]
      decide
    · change ((tHist 2).mul (tHist 5)).avoid = 12
      simp only [show tHist 2 = tExpected 2 from tHistMatches 2, show tHist 5 = tExpected 5 from tHistMatches 5]
      decide
    · change ((tHist 4).mul (tHist 1)).avoid = 1236
      simp only [show tHist 4 = tExpected 4 from tHistMatches 4, show tHist 1 = tExpected 1 from tHistMatches 1]
      decide
    · change ((tHist 1).mul (tHist 4)).avoid = 1236
      simp only [show tHist 1 = tExpected 1 from tHistMatches 1, show tHist 4 = tExpected 4 from tHistMatches 4]
      decide
  simp_rw [hh]
  decide


#print axioms farPair
#print axioms productFarCard
#print axioms rectFarCard
#print axioms coreFarCard

end FalsifaiC7.TenSide
