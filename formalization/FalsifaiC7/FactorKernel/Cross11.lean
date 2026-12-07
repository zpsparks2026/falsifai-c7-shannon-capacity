/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor2
import FalsifaiC7.FactorKernel.Factor3
import FalsifaiC7.FactorKernel.Factor5
import FalsifaiC7.FactorKernel.Factor14
import FalsifaiC7.FactorKernel.Factor15
import FalsifaiC7.FactorKernel.Factor16
import FalsifaiC7.FactorKernel.Factor18
import FalsifaiC7.FactorKernel.Factor19
import FalsifaiC7.FactorKernel.Factor20

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

/-- Exact source-list decomposition, checked by the kernel. -/
private theorem appendAllTrue {a b : List Code} {p : Code → Bool}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  apply List.all_eq_true.mpr
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.all_eq_true.mp ha x hx
  · exact List.all_eq_true.mp hb x hx

private theorem sourceChunks11 : factorLists 11 =
  ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code) ++
  ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code) ++
  ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code) ++
  ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code) ++
  ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code) ++
  ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code) ++
  ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code) ++
  ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code) ++
  ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code) ++
  ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code) ++
  ([16676, 16767] : List Code) := by rfl

private theorem maskCheck11_2 : crossMaskOK (factorLists 11) (factorLists 2) columns2 = true := by
  unfold crossMaskOK
  rw [sourceChunks11]
  have h0 : ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([16676, 16767] : List Code).all
      (fun x => rowMask (factorLists 2).length columns2 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 h10))))))))))
theorem cross11_2 : crossOK 11 2 = true := by
  unfold crossOK
  exact crossFromMask cover2 (by rw [columnsEq2]; exact maskCheck11_2)

private theorem maskCheck11_3 : crossMaskOK (factorLists 11) (factorLists 3) columns3 = true := by
  unfold crossMaskOK
  rw [sourceChunks11]
  have h0 : ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([16676, 16767] : List Code).all
      (fun x => rowMask (factorLists 3).length columns3 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 h10))))))))))
theorem cross11_3 : crossOK 11 3 = true := by
  unfold crossOK
  exact crossFromMask cover3 (by rw [columnsEq3]; exact maskCheck11_3)

private theorem maskCheck11_5 : crossMaskOK (factorLists 11) (factorLists 5) columns5 = true := by
  unfold crossMaskOK
  rw [sourceChunks11]
  have h0 : ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([16676, 16767] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 h10))))))))))
theorem cross11_5 : crossOK 11 5 = true := by
  unfold crossOK
  exact crossFromMask cover5 (by rw [columnsEq5]; exact maskCheck11_5)

private theorem maskCheck11_14 : crossMaskOK (factorLists 11) (factorLists 14) columns14 = true := by
  unfold crossMaskOK
  rw [sourceChunks11]
  have h0 : ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([16676, 16767] : List Code).all
      (fun x => rowMask (factorLists 14).length columns14 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 h10))))))))))
theorem cross11_14 : crossOK 11 14 = true := by
  unfold crossOK
  exact crossFromMask cover14 (by rw [columnsEq14]; exact maskCheck11_14)

private theorem maskCheck11_15 : crossMaskOK (factorLists 11) (factorLists 15) columns15 = true := by
  unfold crossMaskOK
  rw [sourceChunks11]
  have h0 : ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([16676, 16767] : List Code).all
      (fun x => rowMask (factorLists 15).length columns15 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 h10))))))))))
theorem cross11_15 : crossOK 11 15 = true := by
  unfold crossOK
  exact crossFromMask cover15 (by rw [columnsEq15]; exact maskCheck11_15)

private theorem maskCheck11_16 : crossMaskOK (factorLists 11) (factorLists 16) columns16 = true := by
  unfold crossMaskOK
  rw [sourceChunks11]
  have h0 : ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([16676, 16767] : List Code).all
      (fun x => rowMask (factorLists 16).length columns16 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 h10))))))))))
theorem cross11_16 : crossOK 11 16 = true := by
  unfold crossOK
  exact crossFromMask cover16 (by rw [columnsEq16]; exact maskCheck11_16)

private theorem maskCheck11_18 : crossMaskOK (factorLists 11) (factorLists 18) columns18 = true := by
  unfold crossMaskOK
  rw [sourceChunks11]
  have h0 : ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([16676, 16767] : List Code).all
      (fun x => rowMask (factorLists 18).length columns18 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 h10))))))))))
theorem cross11_18 : crossOK 11 18 = true := by
  unfold crossOK
  exact crossFromMask cover18 (by rw [columnsEq18]; exact maskCheck11_18)

private theorem maskCheck11_19 : crossMaskOK (factorLists 11) (factorLists 19) columns19 = true := by
  unfold crossMaskOK
  rw [sourceChunks11]
  have h0 : ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([16676, 16767] : List Code).all
      (fun x => rowMask (factorLists 19).length columns19 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 h10))))))))))
theorem cross11_19 : crossOK 11 19 = true := by
  unfold crossOK
  exact crossFromMask cover19 (by rw [columnsEq19]; exact maskCheck11_19)

private theorem maskCheck11_20 : crossMaskOK (factorLists 11) (factorLists 20) columns20 = true := by
  unfold crossMaskOK
  rw [sourceChunks11]
  have h0 : ([37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720, 796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334, 2476, 2489, 2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([3152, 3165, 3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4845, 4872, 4892, 4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([6281, 6321, 6494, 6521, 6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193, 7208, 7297, 7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7816, 7829, 7933, 7960, 7973, 8069, 8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862, 8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([9369, 9409, 9505, 9576, 9596, 9604, 9749, 9776, 9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452, 10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465, 11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145, 12179, 12241, 12268, 12385, 12412, 12425, 12459, 12548] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048, 13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177, 14190, 14217, 14426, 14488, 14515, 14555] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151, 15191, 15267, 15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402, 16460, 16609, 16636, 16649] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([16676, 16767] : List Code).all
      (fun x => rowMask (factorLists 20).length columns20 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 h10))))))))))
theorem cross11_20 : crossOK 11 20 = true := by
  unfold crossOK
  exact crossFromMask cover20 (by rw [columnsEq20]; exact maskCheck11_20)

theorem crossChecks11 : ∀ j : Fin 21, separation 11 j = true → crossOK 11 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 11 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 11 1 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross11_2
  · exact fun _ => cross11_3
  · intro h
    have hf : separation 11 4 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross11_5
  · intro h
    have hf : separation 11 6 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 11 7 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 11 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 11 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 11 10 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 11 11 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 11 12 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 11 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross11_14
  · exact fun _ => cross11_15
  · exact fun _ => cross11_16
  · intro h
    have hf : separation 11 17 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross11_18
  · exact fun _ => cross11_19
  · exact fun _ => cross11_20
#print axioms crossChecks11
end FalsifaiC7.FactorKernel
