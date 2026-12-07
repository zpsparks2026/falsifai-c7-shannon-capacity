/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT.
   Mathematical data derived from the public LVfa/BPZ/Inan certificate.
   Native finite evaluation is explicit; no registry-grade claim. -/
import FalsifaiC7.HistogramKernel.All
import FalsifaiC7.HistogramKernel.SigmaMapped0
import FalsifaiC7.HistogramKernel.SigmaMapped1
import FalsifaiC7.HistogramKernel.SigmaMapped2
import FalsifaiC7.HistogramKernel.SigmaMapped3
import FalsifaiC7.HistogramKernel.SigmaMapped4
import FalsifaiC7.HistogramKernel.SigmaMapped5
import FalsifaiC7.HistogramKernel.SigmaMapped6
import FalsifaiC7.HistogramKernel.SigmaMapped7
import FalsifaiC7.HistogramKernel.SigmaMapped8
import FalsifaiC7.HistogramKernel.SigmaMapped9
import FalsifaiC7.HistogramKernel.SigmaMapped10
import FalsifaiC7.HistogramKernel.SigmaMapped11
import FalsifaiC7.HistogramKernel.SigmaMapped12
import FalsifaiC7.HistogramKernel.SigmaMapped13
import FalsifaiC7.HistogramKernel.SigmaMapped14
import FalsifaiC7.HistogramKernel.SigmaMapped15
import FalsifaiC7.HistogramKernel.SigmaMapped16
import FalsifaiC7.HistogramKernel.SigmaMapped17
import FalsifaiC7.HistogramKernel.SigmaMapped18
import FalsifaiC7.HistogramKernel.SigmaMapped19
import FalsifaiC7.HistogramKernel.SigmaMapped20
import FalsifaiC7.Factors
import FalsifaiC7.Parity
import FalsifaiC7.DigitArithmetic

namespace FalsifaiC7.FactorMasks
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7 FalsifaiC7.HistogramKernel
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

/-- s* maps (a,b,c,d,e) to (a,2-c,e,b,2-d) modulo seven. -/
def sigma (x : BaseC7.Code) : BaseC7.Code :=
  ⟨(dgt 1 x + 7 * ((9 - dgt 49 x) % 7) + 49 * dgt 2401 x +
    343 * dgt 7 x + 2401 * ((9 - dgt 343 x) % 7)) % 16807, Nat.mod_lt _ (by decide)⟩

def unsigma (x : BaseC7.Code) : BaseC7.Code :=
  ⟨(dgt 1 x + 7 * dgt 343 x + 49 * ((9 - dgt 7 x) % 7) +
    343 * ((9 - dgt 2401 x) % 7) + 2401 * dgt 49 x) % 16807, Nat.mod_lt _ (by decide)⟩

theorem sigmaDigits : ∀ x : BaseC7.Code,
    dgt 1 (sigma x) = dgt 1 x ∧
    dgt 7 (sigma x) = (9 - dgt 49 x) % 7 ∧
    dgt 49 (sigma x) = dgt 2401 x ∧
    dgt 343 (sigma x) = dgt 7 x ∧
    dgt 2401 (sigma x) = (9 - dgt 343 x) % 7 := by
  intro x
  simpa only [sigma, dgt] using
    FalsifaiC7.DigitArithmetic.digitsOfPack
      (dgt 1 x) ((9-dgt 49 x)%7) (dgt 2401 x) (dgt 7 x) ((9-dgt 343 x)%7)
      (dgt_lt 1 x) (Nat.mod_lt _ (by decide)) (dgt_lt 2401 x)
      (dgt_lt 7 x) (Nat.mod_lt _ (by decide))

theorem sigma_inverse : ∀ x : BaseC7.Code, unsigma (sigma x) = x := by
  intro x
  apply Fin.ext
  change (dgt 1 (sigma x) + 7*dgt 343 (sigma x) +
    49*((9-dgt 7 (sigma x))%7) + 343*((9-dgt 2401 (sigma x))%7) +
    2401*dgt 49 (sigma x)) % 16807 = x.val
  rcases sigmaDigits x with ⟨h0,h1,h2,h3,h4⟩
  rw [h0,h1,h2,h3,h4,
    FalsifaiC7.DigitArithmetic.reflectionTwice _ (dgt_lt 49 x),
    FalsifaiC7.DigitArithmetic.reflectionTwice _ (dgt_lt 343 x)]
  exact FalsifaiC7.DigitArithmetic.codeReconstruction x

theorem sigma_injective : Function.Injective sigma := by
  intro x y h
  have hh := congrArg unsigma h
  simpa only [sigma_inverse] using hh

#print axioms sigmaDigits
#print axioms sigma_inverse

theorem reflectPreserves : ∀ a b : Fin 7,
    sconf ((9 - a.val) % 7) ((9 - b.val) % 7) = sconf a.val b.val := by decide

theorem reflectNat (a b : Nat) (ha : a < 7) (hb : b < 7) :
    sconf ((9 - a) % 7) ((9 - b) % 7) = sconf a b :=
  reflectPreserves ⟨a,ha⟩ ⟨b,hb⟩

theorem sigma_conf (x y : BaseC7.Code) : wconf (sigma x) (sigma y) = wconf x y := by
  have hx := sigmaDigits x
  have hy := sigmaDigits y
  unfold wconf
  rw [hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2,
      hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,hy.2.2.2.2]
  rw [reflectNat _ _ (dgt_lt 49 x) (dgt_lt 49 y),
      reflectNat _ _ (dgt_lt 343 x) (dgt_lt 343 y)]
  ac_rfl

def transformedFactorSet (i : Fin 21) : Finset BaseC7.Code :=
  (factorSet i).image sigma

theorem transformedSize (i : Fin 21) : (transformedFactorSet i).card = expectedSizes i := by
  rw [transformedFactorSet, Finset.card_image_of_injOn sigma_injective.injOn, allSizes]

theorem transformedIndependent (i : Fin 21) :
    G5.IsIndepSet ↑(transformedFactorSet i) := by
  intro x hx y hy hn ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have huv : u ≠ v := fun h => hn (congrArg sigma h)
  exact factorIndependent i hu hv huv ⟨huv, by simpa only [sigma_conf] using ha.2⟩

theorem transformedSep (i j : Fin 21) (h : separation i j = true) :
    Sep G5 (transformedFactorSet i) (transformedFactorSet j) := by
  intro x hx y hy hc
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  apply crossSound i j h u hu v hv
  apply (conflict_G5 u v).mpr
  simpa only [sigma_conf] using (conflict_G5 (sigma u) (sigma v)).mp hc

def transformedRealisation : Realisation (Fin 21) separation G5 where
  P := transformedFactorSet
  hindep := transformedIndependent
  hsep := transformedSep

def evenBase : Finset BaseC7.Code := factorSet 1
def oddBase : Finset BaseC7.Code := factorSet 2 ∪ factorSet 3

/-- Empty, even-only, odd-only, both. Recomputed by Lean below. -/
def expected : Fin 21 → Counts :=
  ![⟨0, 320, 39, 0⟩,
    ⟨0, 206, 0, 116⟩,
    ⟨0, 4, 0, 15⟩,
    ⟨0, 0, 0, 26⟩,
    ⟨0, 2, 6, 0⟩,
    ⟨0, 2, 6, 0⟩,
    ⟨0, 2, 6, 0⟩,
    ⟨0, 206, 2, 114⟩,
    ⟨0, 205, 2, 116⟩,
    ⟨0, 206, 2, 115⟩,
    ⟨0, 206, 1, 115⟩,
    ⟨0, 206, 1, 115⟩,
    ⟨0, 206, 0, 117⟩,
    ⟨0, 4, 5, 10⟩,
    ⟨0, 2, 1, 23⟩,
    ⟨0, 2, 0, 24⟩,
    ⟨0, 1, 0, 25⟩,
    ⟨0, 4, 1, 14⟩,
    ⟨0, 4, 1, 14⟩,
    ⟨0, 1, 1, 24⟩,
    ⟨0, 4, 2, 13⟩]

private theorem sigmaImageList0 : (factorLists 0).map sigma = [6877, 5152, 6521, 4845, 5528, 6214, 6890, 5515, 3789, 2756, 4472, 3432, 4158, 3125, 3802, 3112, 700, 2069, 344, 1076, 1762, 37, 720, 24, 14426, 15111, 15788, 16464, 15480, 16157, 15124, 16144, 12023, 13048, 12692, 14110, 12385, 13068, 9967, 10652, 11329, 9604, 11022, 11698, 10665, 11685, 7564, 8240, 7208, 8924, 7933, 8610, 7577, 8596, 6241, 6917, 5884, 6610, 4892, 6254, 4872, 3152, 3829, 2796, 3521, 2489, 3165, 2476, 4192, 64, 1433, 2109, 440, 1802, 77, 1789, 16184, 15151, 15828, 14844, 15520, 14488, 15507, 12412, 13781, 12056, 12788, 14150, 12425, 13794, 11725, 10692, 11369, 10385, 11062, 10029, 11745, 11048, 9329, 7604, 8287, 7297, 7973, 9342, 7960, 5604, 6281, 5248, 6964, 5973, 6650, 5617, 6637, 2516, 3192, 4561, 2885, 3568, 4254, 2529, 3555, 1829, 111, 796, 1473, 2198, 1165, 1842, 1152, 15547, 14515, 15191, 15924, 16609, 14884, 14871, 14177, 12459, 13144, 13821, 12145, 13514, 14190, 11088, 10056, 10732, 9749, 11465, 10425, 11102, 10412, 8007, 9369, 7644, 9062, 7337, 8706, 7324, 4968, 6684, 5644, 6321, 5337, 6013, 4981, 6000, 4281, 2556, 3925, 4650, 2932, 4294, 2912, 1192, 1869, 836, 1562, 529, 516, 2232, 14911, 16280, 14555, 15287, 16649, 15267, 16636, 13541, 14217, 13184, 13910, 12877, 13554, 12179, 12864, 10452, 11821, 10096, 10828, 9789, 10465, 9776, 7364, 8733, 9409, 8425, 9102, 7384, 8069, 9089, 6047, 5008, 5684, 7102, 5377, 6746, 5364, 3644, 4321, 2603, 3288, 4014, 4690, 3658, 4677, 556, 1232, 200, 925, 1609, 2294, 912, 1589, 16676, 14958, 16320, 14644, 16013, 14631, 16000, 12904, 13581, 12548, 13273, 12241, 13957, 12917, 13937, 9816, 10499, 11185, 11861, 10185, 11554, 9829, 11541, 9129, 8096, 8773, 7789, 9505, 8465, 9142, 8452, 5404, 6773, 6775, 5048, 6466, 7142, 5424, 7129, 3008, 3684, 3377, 4054, 3021, 4041, 2321, 2323, 596, 1960, 1965, 289, 972, 2334, 952, 15683, 15376, 16402, 15363, 12268, 12944, 14313, 12637, 13320, 12281, 13300, 11581, 9856, 11225, 11950, 10917, 11594, 10904, 8492, 7460, 8136, 8862, 7829, 7816, 5455, 6138, 5099, 5824, 7193, 5468, 7180, 4768, 3735, 4412, 2743, 4105, 4781, 1680, 647, 1323, 340, 1016, 1700, 2385, 1003, 16091, 16767, 15049, 16460, 14735, 16104, 14722, 13002, 14028, 12646, 13672, 14048, 11632, 9907, 10590, 12001, 10276, 10281, 11645, 10263, 8543, 9220, 8187, 8913, 9596, 8556, 9576] := by
  decide +kernel

private theorem sigmaMasks0 : (factorLists 0).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (false,true), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (false,true), (true,false), (false,true), (true,false), (true,false), (false,true), (true,false), (true,false), (false,true), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (false,true), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (false,true), (false,true), (true,false), (false,true), (true,false), (true,false), (false,true), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false)] := by
  calc
    _ = ((factorLists 0).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([6877, 5152, 6521, 4845, 5528, 6214, 6890, 5515, 3789, 2756, 4472, 3432, 4158, 3125, 3802, 3112, 700, 2069, 344, 1076, 1762, 37, 720, 24, 14426, 15111, 15788, 16464, 15480, 16157, 15124, 16144, 12023, 13048, 12692, 14110, 12385, 13068, 9967, 10652, 11329, 9604, 11022, 11698, 10665, 11685, 7564, 8240, 7208, 8924, 7933, 8610, 7577, 8596, 6241, 6917, 5884, 6610, 4892, 6254, 4872, 3152, 3829, 2796, 3521, 2489, 3165, 2476, 4192, 64, 1433, 2109, 440, 1802, 77, 1789, 16184, 15151, 15828, 14844, 15520, 14488, 15507, 12412, 13781, 12056, 12788, 14150, 12425, 13794, 11725, 10692, 11369, 10385, 11062, 10029, 11745, 11048, 9329, 7604, 8287, 7297, 7973, 9342, 7960, 5604, 6281, 5248, 6964, 5973, 6650, 5617, 6637, 2516, 3192, 4561, 2885, 3568, 4254, 2529, 3555, 1829, 111, 796, 1473, 2198, 1165, 1842, 1152, 15547, 14515, 15191, 15924, 16609, 14884, 14871, 14177, 12459, 13144, 13821, 12145, 13514, 14190, 11088, 10056, 10732, 9749, 11465, 10425, 11102, 10412, 8007, 9369, 7644, 9062, 7337, 8706, 7324, 4968, 6684, 5644, 6321, 5337, 6013, 4981, 6000, 4281, 2556, 3925, 4650, 2932, 4294, 2912, 1192, 1869, 836, 1562, 529, 516, 2232, 14911, 16280, 14555, 15287, 16649, 15267, 16636, 13541, 14217, 13184, 13910, 12877, 13554, 12179, 12864, 10452, 11821, 10096, 10828, 9789, 10465, 9776, 7364, 8733, 9409, 8425, 9102, 7384, 8069, 9089, 6047, 5008, 5684, 7102, 5377, 6746, 5364, 3644, 4321, 2603, 3288, 4014, 4690, 3658, 4677, 556, 1232, 200, 925, 1609, 2294, 912, 1589, 16676, 14958, 16320, 14644, 16013, 14631, 16000, 12904, 13581, 12548, 13273, 12241, 13957, 12917, 13937, 9816, 10499, 11185, 11861, 10185, 11554, 9829, 11541, 9129, 8096, 8773, 7789, 9505, 8465, 9142, 8452, 5404, 6773, 6775, 5048, 6466, 7142, 5424, 7129, 3008, 3684, 3377, 4054, 3021, 4041, 2321, 2323, 596, 1960, 1965, 289, 972, 2334, 952, 15683, 15376, 16402, 15363, 12268, 12944, 14313, 12637, 13320, 12281, 13300, 11581, 9856, 11225, 11950, 10917, 11594, 10904, 8492, 7460, 8136, 8862, 7829, 7816, 5455, 6138, 5099, 5824, 7193, 5468, 7180, 4768, 3735, 4412, 2743, 4105, 4781, 1680, 647, 1323, 340, 1016, 1700, 2385, 1003, 16091, 16767, 15049, 16460, 14735, 16104, 14722, 13002, 14028, 12646, 13672, 14048, 11632, 9907, 10590, 12001, 10276, 10281, 11645, 10263, 8543, 9220, 8187, 8913, 9596, 8556, 9576] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList0
    _ = _ := sigmaMapped0

private theorem sigmaImageList1 : (factorLists 1).map sigma = [6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 16400, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 15083, 14731, 12659, 12307, 14363, 14053, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] := by
  decide +kernel

private theorem sigmaMasks1 : (factorLists 1).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false)] := by
  calc
    _ = ((factorLists 1).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 16400, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 15083, 14731, 12659, 12307, 14363, 14053, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList1
    _ = _ := sigmaMapped1

private theorem sigmaImageList2 : (factorLists 2).map sigma = [5848, 839, 15953, 13529, 3660, 15307, 15992, 13239, 13925, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13016, 13696, 11283] := by
  decide +kernel

private theorem sigmaMasks2 : (factorLists 2).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 2).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([5848, 839, 15953, 13529, 3660, 15307, 15992, 13239, 13925, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13016, 13696, 11283] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList2
    _ = _ := sigmaMapped2

private theorem sigmaImageList3 : (factorLists 3).map sigma = [1749, 15136, 13069, 13761, 13404, 8601, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 1321, 15708, 16388, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 13368, 13011, 7511] := by
  decide +kernel

private theorem sigmaMasks3 : (factorLists 3).map (fun x => histogramMask (sigma x)) =
    [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 3).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([1749, 15136, 13069, 13761, 13404, 8601, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 1321, 15708, 16388, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 13368, 13011, 7511] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList3
    _ = _ := sigmaMapped3

private theorem sigmaImageList4 : (factorLists 4).map sigma = [13364, 16040, 15643, 4092, 12277, 8505, 13425, 15910] := by
  decide +kernel

private theorem sigmaMasks4 : (factorLists 4).map (fun x => histogramMask (sigma x)) =
    [(false,true), (false,true), (true,false), (true,false), (false,true), (false,true), (false,true), (false,true)] := by
  calc
    _ = ((factorLists 4).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([13364, 16040, 15643, 4092, 12277, 8505, 13425, 15910] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList4
    _ = _ := sigmaMapped4

private theorem sigmaImageList5 : (factorLists 5).map sigma = [13425, 16204, 15685, 16046, 10219, 8505, 6494, 13364] := by
  decide +kernel

private theorem sigmaMasks5 : (factorLists 5).map (fun x => histogramMask (sigma x)) =
    [(false,true), (false,true), (true,false), (false,true), (false,true), (false,true), (true,false), (false,true)] := by
  calc
    _ = ((factorLists 5).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([13425, 16204, 15685, 16046, 10219, 8505, 6494, 13364] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList5
    _ = _ := sigmaMapped5

private theorem sigmaImageList6 : (factorLists 6).map sigma = [15910, 15643, 6110, 16040, 12277, 4092, 13677, 13358] := by
  decide +kernel

private theorem sigmaMasks6 : (factorLists 6).map (fun x => histogramMask (sigma x)) =
    [(false,true), (true,false), (false,true), (false,true), (false,true), (true,false), (false,true), (false,true)] := by
  calc
    _ = ((factorLists 6).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([15910, 15643, 6110, 16040, 12277, 4092, 13677, 13358] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList6
    _ = _ := sigmaMapped6

private theorem sigmaImageList7 : (factorLists 7).map sigma = [6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 16400, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 14731, 12659, 12307, 14363, 14053, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863, 13158, 14733] := by
  decide +kernel

private theorem sigmaMasks7 : (factorLists 7).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (false,true), (false,true)] := by
  calc
    _ = ((factorLists 7).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 16400, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 14731, 12659, 12307, 14363, 14053, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863, 13158, 14733] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList7
    _ = _ := sigmaMapped7

private theorem sigmaImageList8 : (factorLists 8).map sigma = [6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13110, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 10855, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 14731, 14733, 16449, 12659, 12307, 14363, 14053, 13362, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] := by
  decide +kernel

private theorem sigmaMasks8 : (factorLists 8).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (false,true), (false,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false)] := by
  calc
    _ = ((factorLists 8).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13110, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 10855, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 14731, 14733, 16449, 12659, 12307, 14363, 14053, 13362, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList8
    _ = _ := sigmaMapped8

private theorem sigmaImageList9 : (factorLists 9).map sigma = [6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13110, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 14731, 14733, 16449, 12659, 12307, 14363, 14053, 13362, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] := by
  decide +kernel

private theorem sigmaMasks9 : (factorLists 9).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (false,true), (false,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false)] := by
  calc
    _ = ((factorLists 9).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13110, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 14731, 14733, 16449, 12659, 12307, 14363, 14053, 13362, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList9
    _ = _ := sigmaMapped9

private theorem sigmaImageList10 : (factorLists 10).map sigma = [6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 16349, 15657, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 16400, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 15083, 14731, 12659, 12307, 14363, 14053, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] := by
  decide +kernel

private theorem sigmaMasks10 : (factorLists 10).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (false,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false)] := by
  calc
    _ = ((factorLists 10).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 16349, 15657, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 16400, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 15083, 14731, 12659, 12307, 14363, 14053, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList10
    _ = _ := sigmaMapped10

private theorem sigmaImageList11 : (factorLists 11).map sigma = [6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 13158, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 16400, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 15083, 14731, 12659, 12307, 14363, 14053, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] := by
  decide +kernel

private theorem sigmaMasks11 : (factorLists 11).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (false,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false)] := by
  calc
    _ = ((factorLists 11).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 13158, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 16400, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11605, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 16775, 16423, 15386, 15083, 14731, 12659, 12307, 14363, 14053, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList11
    _ = _ := sigmaMapped11

private theorem sigmaImageList12 : (factorLists 12).map sigma = [6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11948, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 2043, 16775, 16423, 15386, 15083, 14731, 12659, 12307, 14363, 14053, 13705, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] := by
  decide +kernel

private theorem sigmaMasks12 : (factorLists 12).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,false), (true,false), (true,false), (true,true), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,false), (true,false), (true,true), (true,false), (true,true), (true,false), (true,true), (true,false), (true,false), (true,false)] := by
  calc
    _ = ((factorLists 12).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([6533, 5496, 6181, 5151, 4841, 6890, 6885, 2416, 4472, 3477, 4162, 3125, 2773, 2768, 700, 1392, 348, 45, 1409, 2094, 1057, 1052, 1737, 16483, 15439, 16124, 14784, 14427, 12360, 12008, 14106, 12712, 11681, 10644, 11329, 10292, 10977, 9989, 9632, 9637, 7564, 7212, 9261, 8280, 8958, 7921, 7923, 8606, 5892, 6577, 5540, 6225, 5237, 4892, 6936, 2812, 2460, 4509, 3521, 4213, 3169, 3854, 1096, 1781, 744, 1429, 392, 89, 2138, 14471, 16520, 15180, 15866, 14828, 14823, 12756, 13441, 12404, 12101, 14150, 13113, 13798, 13108, 13793, 11725, 10695, 10385, 11070, 10033, 9676, 7615, 7256, 9354, 8317, 9002, 7960, 8645, 6973, 5936, 6628, 5633, 6318, 5281, 4929, 4924, 2856, 2504, 4602, 3565, 4250, 3213, 3905, 3208, 3893, 1147, 1832, 788, 1473, 485, 133, 14515, 16564, 15576, 16261, 15231, 14874, 13837, 12800, 13485, 12448, 12145, 9720, 11769, 10732, 11417, 10436, 11114, 10077, 10079, 8004, 8689, 7652, 7307, 9398, 8361, 9046, 8356, 9041, 4968, 7017, 5980, 6665, 5677, 6369, 5325, 3252, 3937, 2900, 2548, 4646, 3609, 4294, 2221, 1184, 1869, 1566, 529, 177, 172, 14911, 14566, 16657, 15620, 16305, 15268, 15263, 15948, 13195, 13881, 12541, 12189, 14238, 14233, 9771, 11813, 10825, 11510, 10473, 11158, 10116, 8048, 8733, 7696, 7393, 9449, 8400, 9092, 5012, 7061, 6073, 6758, 5721, 5369, 5364, 3303, 3981, 2944, 2641, 4690, 3648, 4333, 4338, 2265, 1228, 1913, 925, 1610, 580, 223, 14955, 14603, 16708, 15664, 16349, 14277, 12887, 13573, 12585, 12233, 10160, 9808, 11864, 10869, 11554, 10517, 11202, 11197, 8444, 9129, 8092, 8784, 7789, 7437, 9486, 9481, 5751, 5056, 7105, 6124, 6802, 5765, 4377, 3340, 4025, 2995, 2685, 4734, 2671, 260, 2316, 2006, 969, 1654, 617, 955, 15351, 14999, 14696, 16745, 13969, 12981, 12629, 12272, 10204, 10889, 9852, 11950, 11948, 9525, 9173, 8136, 8821, 7833, 5802, 6480, 5443, 5140, 7189, 6832, 4764, 3727, 4412, 3424, 3079, 2722, 999, 647, 295, 1708, 2400, 2043, 16775, 16423, 15386, 15083, 14731, 12659, 12307, 14363, 14053, 13705, 10943, 11628, 10591, 10288, 9936, 11642, 11980, 9560, 8572, 9257, 8220, 7863] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList12
    _ = _ := sigmaMapped12

private theorem sigmaImageList13 : (factorLists 13).map sigma = [5848, 15910, 839, 13529, 15307, 15992, 13239, 13925, 6110, 6450, 16043, 12277, 1684, 1356, 2041, 15738, 13677, 13358, 13696] := by
  decide +kernel

private theorem sigmaMasks13 : (factorLists 13).map (fun x => histogramMask (sigma x)) =
    [(true,false), (false,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (false,true), (true,false), (true,true), (false,true), (true,true), (true,true), (true,true), (true,true), (false,true), (false,true), (true,true)] := by
  calc
    _ = ((factorLists 13).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([5848, 15910, 839, 13529, 15307, 15992, 13239, 13925, 6110, 6450, 16043, 12277, 1684, 1356, 2041, 15738, 13677, 13358, 13696] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList13
    _ = _ := sigmaMapped13

private theorem sigmaImageList14 : (factorLists 14).map sigma = [1749, 15136, 13069, 13761, 13404, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16046, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 6494, 13368, 13011, 7511] := by
  decide +kernel

private theorem sigmaMasks14 : (factorLists 14).map (fun x => histogramMask (sigma x)) =
    [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (false,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 14).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([1749, 15136, 13069, 13761, 13404, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16046, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 6494, 13368, 13011, 7511] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList14
    _ = _ := sigmaMapped14

private theorem sigmaImageList15 : (factorLists 15).map sigma = [1749, 15136, 13069, 13761, 13404, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16388, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 6494, 13368, 13011, 7511] := by
  decide +kernel

private theorem sigmaMasks15 : (factorLists 15).map (fun x => histogramMask (sigma x)) =
    [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 15).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([1749, 15136, 13069, 13761, 13404, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16388, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 6494, 13368, 13011, 7511] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList15
    _ = _ := sigmaMapped15

private theorem sigmaImageList16 : (factorLists 16).map sigma = [1749, 15136, 13069, 13761, 13404, 8601, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16388, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 13368, 13011, 7511] := by
  decide +kernel

private theorem sigmaMasks16 : (factorLists 16).map (fun x => histogramMask (sigma x)) =
    [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 16).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([1749, 15136, 13069, 13761, 13404, 8601, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16388, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 13368, 13011, 7511] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList16
    _ = _ := sigmaMapped16

private theorem sigmaImageList17 : (factorLists 17).map sigma = [5848, 15910, 839, 13529, 3660, 15307, 15992, 13239, 13925, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13016, 13696, 11283] := by
  decide +kernel

private theorem sigmaMasks17 : (factorLists 17).map (fun x => histogramMask (sigma x)) =
    [(true,false), (false,true), (true,false), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 17).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([5848, 15910, 839, 13529, 3660, 15307, 15992, 13239, 13925, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13016, 13696, 11283] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList17
    _ = _ := sigmaMapped17

private theorem sigmaImageList18 : (factorLists 18).map sigma = [5848, 839, 15953, 13529, 15307, 15992, 13239, 13925, 6110, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13016, 13696, 11283] := by
  decide +kernel

private theorem sigmaMasks18 : (factorLists 18).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (false,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 18).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([5848, 839, 15953, 13529, 15307, 15992, 13239, 13925, 6110, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13016, 13696, 11283] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList18
    _ = _ := sigmaMapped18

private theorem sigmaImageList19 : (factorLists 19).map sigma = [1749, 15136, 13069, 13761, 13404, 8601, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16046, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 13368, 13011, 7511] := by
  decide +kernel

private theorem sigmaMasks19 : (factorLists 19).map (fun x => histogramMask (sigma x)) =
    [(true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,false), (true,true), (false,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 19).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([1749, 15136, 13069, 13761, 13404, 8601, 15490, 16175, 11373, 2177, 14194, 6406, 10512, 15685, 15708, 16046, 13666, 10913, 10556, 11248, 7481, 6504, 6147, 13368, 13011, 7511] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList19
    _ = _ := sigmaMapped19

private theorem sigmaImageList20 : (factorLists 20).map sigma = [5848, 839, 15953, 13529, 15307, 15992, 13239, 13925, 6110, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13358, 13696, 11283] := by
  decide +kernel

private theorem sigmaMasks20 : (factorLists 20).map (fun x => histogramMask (sigma x)) =
    [(true,false), (true,false), (true,true), (true,false), (true,true), (true,true), (true,true), (true,true), (false,true), (true,false), (true,true), (true,true), (true,true), (true,true), (true,true), (true,true), (false,true), (true,true), (true,true)] := by
  calc
    _ = ((factorLists 20).map sigma).map histogramMask := by
      simp only [List.map_map, Function.comp_def]
    _ = ([5848, 839, 15953, 13529, 15307, 15992, 13239, 13925, 6110, 6450, 16043, 14328, 1684, 1356, 2041, 15738, 13358, 13696, 11283] : List BaseC7.Code).map histogramMask :=
      congrArg (List.map histogramMask) sigmaImageList20
    _ = _ := sigmaMapped20

theorem histMatches : ∀ (i : Fin 21) (m : Mask),
    profile (transformedFactorSet i) (graphMask G5 evenBase oddBase) m =
      (expected i).get m := by
  intro i m
  change profile ((factorSet i).image sigma)
      (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3)) m = (expected i).get m
  rw [profileMapViaMasks sigma sigma_injective i m]
  fin_cases i
  · change (((factorLists 0).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 0).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks0).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 1).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 1).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks1).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 2).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 2).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks2).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 3).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 3).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks3).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 4).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 4).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks4).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 5).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 5).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks5).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 6).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 6).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks6).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 7).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 7).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks7).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 8).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 8).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks8).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 9).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 9).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks9).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 10).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 10).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks10).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 11).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 11).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks11).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 12).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 12).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks12).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 13).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 13).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks13).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 14).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 14).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks14).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 15).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 15).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks15).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 16).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 16).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks16).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 17).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 17).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks17).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 18).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 18).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks18).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 19).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 19).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks19).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · change (((factorLists 20).map (fun x => histogramMask (sigma x))).filter
        (fun z => decide (z = m))).length = (expected 20).get m
    refine (congrArg (fun xs : List Mask => (xs.filter (fun z => decide (z = m))).length)
      sigmaMasks20).trans ?_
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel


/-- Executable histogram recurrence for the public side-code row. -/
def rowCounts : List (Fin 21) → Counts
  | [] => Counts.one
  | i :: is => (expected i).mul (rowCounts is)

def rowFar (row : List (Fin 21)) : Nat := (rowCounts row).avoid

#print axioms sigma_conf
#print axioms transformedRealisation
#print axioms histMatches
end FalsifaiC7.FactorMasks
