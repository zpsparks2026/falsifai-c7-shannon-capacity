/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor4
import FalsifaiC7.FactorKernel.Factor5
import FalsifaiC7.FactorKernel.Factor6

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

private theorem sourceChunks0 : factorLists 0 =
  ([45, 56, 137, 148, 215, 229, 289, 314, 373, 404, 440, 464, 525, 556, 617, 655, 700, 781, 792, 859, 873, 884, 951, 983, 1035, 1048, 1109, 1169, 1200, 1261, 1292, 1360] : List Code) ++
  ([1376, 1393, 1485, 1566, 1577, 1644, 1728, 1741, 1802, 1813, 1894, 1954, 1985, 2053, 2069, 2129, 2161, 2197, 2221, 2282, 2313, 2380, 2433, 2493, 2524, 2585, 2603, 2677, 2695, 2760, 2821, 2852] : List Code) ++
  ([2912, 2944, 3004, 3043, 3079, 3088, 3169, 3229, 3247, 3321, 3332, 3420, 3465, 3496, 3557, 3588, 3648, 3680, 3747, 3781, 3862, 3873, 3940, 4014, 4025, 4106, 4158, 4189, 4250, 4281, 4342, 4373] : List Code) ++
  ([4409, 4440, 4506, 4517, 4584, 4609, 4669, 4750, 4768, 4820, 4881, 4912, 4948, 4972, 5033, 5064, 5132, 5148, 5208, 5289, 5300, 5367, 5381, 5392, 5466, 5525, 5543, 5556, 5617, 5677, 5708, 5769] : List Code) ++
  ([5807, 5852, 5884, 5944, 6012, 6025, 6036, 6135, 6218, 6236, 6249, 6310, 6321, 6402, 6462, 6545, 6577, 6637, 6669, 6705, 6729, 6790, 6828, 6880, 6954, 6965, 7046, 7057, 7138, 7156, 7208, 7244] : List Code) ++
  ([7268, 7329, 7360, 7420, 7452, 7519, 7585, 7596, 7677, 7737, 7755, 7829, 7847, 7912, 7973, 8004, 8065, 8096, 8195, 8231, 8240, 8321, 8332, 8399, 8473, 8491, 8572, 8606, 8666, 8697, 8758, 8789] : List Code) ++
  ([8850, 8875, 8888, 8933, 9014, 9025, 9092, 9117, 9177, 9216, 9261, 9342, 9402, 9433, 9494, 9512, 9525, 9593, 9631, 9656, 9716, 9797, 9808, 9889, 9907, 9972, 10033, 10051, 10064, 10125, 10185, 10217] : List Code) ++
  ([10284, 10300, 10360, 10392, 10452, 10520, 10533, 10551, 10612, 10677, 10695, 10769, 10780, 10861, 10879, 10960, 10993, 11054, 11085, 11145, 11177, 11213, 11237, 11305, 11321, 11388, 11402, 11462, 11473, 11554, 11565, 11653] : List Code) ++
  ([11698, 11729, 11790, 11821, 11857, 11881, 11942, 11980, 12012, 12093, 12095, 12104, 12185, 12245, 12263, 12344, 12360, 12420, 12512, 12573, 12604, 12672, 12737, 12739, 12748, 12824, 12829, 12840, 12907, 12981, 12999, 13156] : List Code) ++
  ([13248, 13266, 13347, 13381, 13441, 13522, 13533, 13600, 13625, 13692, 13758, 13769, 13850, 13910, 13941, 14002, 14040, 14085, 14117, 14177, 14238, 14269, 14368, 14415, 14482, 14507, 14567, 14648, 14659, 14747, 14792, 14823] : List Code) ++
  ([14884, 14902, 14976, 15036, 15120, 15151, 15211, 15243, 15303, 15371, 15384, 15402, 15468, 15528, 15546, 15620, 15631, 15712, 15730, 15795, 15813, 15887, 15905, 16064, 16161, 16172, 16239, 16313, 16324, 16329, 16405, 16423] : List Code) ++
  ([16488, 16549, 16580, 16641, 16708, 16732, 16800] : List Code) := by rfl

private theorem maskCheck0_4 : crossMaskOK (factorLists 0) (factorLists 4) columns4 = true := by
  unfold crossMaskOK
  rw [sourceChunks0]
  have h0 : ([45, 56, 137, 148, 215, 229, 289, 314, 373, 404, 440, 464, 525, 556, 617, 655, 700, 781, 792, 859, 873, 884, 951, 983, 1035, 1048, 1109, 1169, 1200, 1261, 1292, 1360] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1376, 1393, 1485, 1566, 1577, 1644, 1728, 1741, 1802, 1813, 1894, 1954, 1985, 2053, 2069, 2129, 2161, 2197, 2221, 2282, 2313, 2380, 2433, 2493, 2524, 2585, 2603, 2677, 2695, 2760, 2821, 2852] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([2912, 2944, 3004, 3043, 3079, 3088, 3169, 3229, 3247, 3321, 3332, 3420, 3465, 3496, 3557, 3588, 3648, 3680, 3747, 3781, 3862, 3873, 3940, 4014, 4025, 4106, 4158, 4189, 4250, 4281, 4342, 4373] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4409, 4440, 4506, 4517, 4584, 4609, 4669, 4750, 4768, 4820, 4881, 4912, 4948, 4972, 5033, 5064, 5132, 5148, 5208, 5289, 5300, 5367, 5381, 5392, 5466, 5525, 5543, 5556, 5617, 5677, 5708, 5769] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([5807, 5852, 5884, 5944, 6012, 6025, 6036, 6135, 6218, 6236, 6249, 6310, 6321, 6402, 6462, 6545, 6577, 6637, 6669, 6705, 6729, 6790, 6828, 6880, 6954, 6965, 7046, 7057, 7138, 7156, 7208, 7244] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7268, 7329, 7360, 7420, 7452, 7519, 7585, 7596, 7677, 7737, 7755, 7829, 7847, 7912, 7973, 8004, 8065, 8096, 8195, 8231, 8240, 8321, 8332, 8399, 8473, 8491, 8572, 8606, 8666, 8697, 8758, 8789] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([8850, 8875, 8888, 8933, 9014, 9025, 9092, 9117, 9177, 9216, 9261, 9342, 9402, 9433, 9494, 9512, 9525, 9593, 9631, 9656, 9716, 9797, 9808, 9889, 9907, 9972, 10033, 10051, 10064, 10125, 10185, 10217] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([10284, 10300, 10360, 10392, 10452, 10520, 10533, 10551, 10612, 10677, 10695, 10769, 10780, 10861, 10879, 10960, 10993, 11054, 11085, 11145, 11177, 11213, 11237, 11305, 11321, 11388, 11402, 11462, 11473, 11554, 11565, 11653] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([11698, 11729, 11790, 11821, 11857, 11881, 11942, 11980, 12012, 12093, 12095, 12104, 12185, 12245, 12263, 12344, 12360, 12420, 12512, 12573, 12604, 12672, 12737, 12739, 12748, 12824, 12829, 12840, 12907, 12981, 12999, 13156] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([13248, 13266, 13347, 13381, 13441, 13522, 13533, 13600, 13625, 13692, 13758, 13769, 13850, 13910, 13941, 14002, 14040, 14085, 14117, 14177, 14238, 14269, 14368, 14415, 14482, 14507, 14567, 14648, 14659, 14747, 14792, 14823] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([14884, 14902, 14976, 15036, 15120, 15151, 15211, 15243, 15303, 15371, 15384, 15402, 15468, 15528, 15546, 15620, 15631, 15712, 15730, 15795, 15813, 15887, 15905, 16064, 16161, 16172, 16239, 16313, 16324, 16329, 16405, 16423] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  have h11 : ([16488, 16549, 16580, 16641, 16708, 16732, 16800] : List Code).all
      (fun x => rowMask (factorLists 4).length columns4 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 (appendAllTrue h10 h11)))))))))))
theorem cross0_4 : crossOK 0 4 = true := by
  unfold crossOK
  exact crossFromMask cover4 (by rw [columnsEq4]; exact maskCheck0_4)

private theorem maskCheck0_5 : crossMaskOK (factorLists 0) (factorLists 5) columns5 = true := by
  unfold crossMaskOK
  rw [sourceChunks0]
  have h0 : ([45, 56, 137, 148, 215, 229, 289, 314, 373, 404, 440, 464, 525, 556, 617, 655, 700, 781, 792, 859, 873, 884, 951, 983, 1035, 1048, 1109, 1169, 1200, 1261, 1292, 1360] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1376, 1393, 1485, 1566, 1577, 1644, 1728, 1741, 1802, 1813, 1894, 1954, 1985, 2053, 2069, 2129, 2161, 2197, 2221, 2282, 2313, 2380, 2433, 2493, 2524, 2585, 2603, 2677, 2695, 2760, 2821, 2852] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([2912, 2944, 3004, 3043, 3079, 3088, 3169, 3229, 3247, 3321, 3332, 3420, 3465, 3496, 3557, 3588, 3648, 3680, 3747, 3781, 3862, 3873, 3940, 4014, 4025, 4106, 4158, 4189, 4250, 4281, 4342, 4373] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4409, 4440, 4506, 4517, 4584, 4609, 4669, 4750, 4768, 4820, 4881, 4912, 4948, 4972, 5033, 5064, 5132, 5148, 5208, 5289, 5300, 5367, 5381, 5392, 5466, 5525, 5543, 5556, 5617, 5677, 5708, 5769] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([5807, 5852, 5884, 5944, 6012, 6025, 6036, 6135, 6218, 6236, 6249, 6310, 6321, 6402, 6462, 6545, 6577, 6637, 6669, 6705, 6729, 6790, 6828, 6880, 6954, 6965, 7046, 7057, 7138, 7156, 7208, 7244] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7268, 7329, 7360, 7420, 7452, 7519, 7585, 7596, 7677, 7737, 7755, 7829, 7847, 7912, 7973, 8004, 8065, 8096, 8195, 8231, 8240, 8321, 8332, 8399, 8473, 8491, 8572, 8606, 8666, 8697, 8758, 8789] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([8850, 8875, 8888, 8933, 9014, 9025, 9092, 9117, 9177, 9216, 9261, 9342, 9402, 9433, 9494, 9512, 9525, 9593, 9631, 9656, 9716, 9797, 9808, 9889, 9907, 9972, 10033, 10051, 10064, 10125, 10185, 10217] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([10284, 10300, 10360, 10392, 10452, 10520, 10533, 10551, 10612, 10677, 10695, 10769, 10780, 10861, 10879, 10960, 10993, 11054, 11085, 11145, 11177, 11213, 11237, 11305, 11321, 11388, 11402, 11462, 11473, 11554, 11565, 11653] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([11698, 11729, 11790, 11821, 11857, 11881, 11942, 11980, 12012, 12093, 12095, 12104, 12185, 12245, 12263, 12344, 12360, 12420, 12512, 12573, 12604, 12672, 12737, 12739, 12748, 12824, 12829, 12840, 12907, 12981, 12999, 13156] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([13248, 13266, 13347, 13381, 13441, 13522, 13533, 13600, 13625, 13692, 13758, 13769, 13850, 13910, 13941, 14002, 14040, 14085, 14117, 14177, 14238, 14269, 14368, 14415, 14482, 14507, 14567, 14648, 14659, 14747, 14792, 14823] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([14884, 14902, 14976, 15036, 15120, 15151, 15211, 15243, 15303, 15371, 15384, 15402, 15468, 15528, 15546, 15620, 15631, 15712, 15730, 15795, 15813, 15887, 15905, 16064, 16161, 16172, 16239, 16313, 16324, 16329, 16405, 16423] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  have h11 : ([16488, 16549, 16580, 16641, 16708, 16732, 16800] : List Code).all
      (fun x => rowMask (factorLists 5).length columns5 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 (appendAllTrue h10 h11)))))))))))
theorem cross0_5 : crossOK 0 5 = true := by
  unfold crossOK
  exact crossFromMask cover5 (by rw [columnsEq5]; exact maskCheck0_5)

private theorem maskCheck0_6 : crossMaskOK (factorLists 0) (factorLists 6) columns6 = true := by
  unfold crossMaskOK
  rw [sourceChunks0]
  have h0 : ([45, 56, 137, 148, 215, 229, 289, 314, 373, 404, 440, 464, 525, 556, 617, 655, 700, 781, 792, 859, 873, 884, 951, 983, 1035, 1048, 1109, 1169, 1200, 1261, 1292, 1360] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h1 : ([1376, 1393, 1485, 1566, 1577, 1644, 1728, 1741, 1802, 1813, 1894, 1954, 1985, 2053, 2069, 2129, 2161, 2197, 2221, 2282, 2313, 2380, 2433, 2493, 2524, 2585, 2603, 2677, 2695, 2760, 2821, 2852] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h2 : ([2912, 2944, 3004, 3043, 3079, 3088, 3169, 3229, 3247, 3321, 3332, 3420, 3465, 3496, 3557, 3588, 3648, 3680, 3747, 3781, 3862, 3873, 3940, 4014, 4025, 4106, 4158, 4189, 4250, 4281, 4342, 4373] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h3 : ([4409, 4440, 4506, 4517, 4584, 4609, 4669, 4750, 4768, 4820, 4881, 4912, 4948, 4972, 5033, 5064, 5132, 5148, 5208, 5289, 5300, 5367, 5381, 5392, 5466, 5525, 5543, 5556, 5617, 5677, 5708, 5769] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h4 : ([5807, 5852, 5884, 5944, 6012, 6025, 6036, 6135, 6218, 6236, 6249, 6310, 6321, 6402, 6462, 6545, 6577, 6637, 6669, 6705, 6729, 6790, 6828, 6880, 6954, 6965, 7046, 7057, 7138, 7156, 7208, 7244] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h5 : ([7268, 7329, 7360, 7420, 7452, 7519, 7585, 7596, 7677, 7737, 7755, 7829, 7847, 7912, 7973, 8004, 8065, 8096, 8195, 8231, 8240, 8321, 8332, 8399, 8473, 8491, 8572, 8606, 8666, 8697, 8758, 8789] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h6 : ([8850, 8875, 8888, 8933, 9014, 9025, 9092, 9117, 9177, 9216, 9261, 9342, 9402, 9433, 9494, 9512, 9525, 9593, 9631, 9656, 9716, 9797, 9808, 9889, 9907, 9972, 10033, 10051, 10064, 10125, 10185, 10217] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h7 : ([10284, 10300, 10360, 10392, 10452, 10520, 10533, 10551, 10612, 10677, 10695, 10769, 10780, 10861, 10879, 10960, 10993, 11054, 11085, 11145, 11177, 11213, 11237, 11305, 11321, 11388, 11402, 11462, 11473, 11554, 11565, 11653] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h8 : ([11698, 11729, 11790, 11821, 11857, 11881, 11942, 11980, 12012, 12093, 12095, 12104, 12185, 12245, 12263, 12344, 12360, 12420, 12512, 12573, 12604, 12672, 12737, 12739, 12748, 12824, 12829, 12840, 12907, 12981, 12999, 13156] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h9 : ([13248, 13266, 13347, 13381, 13441, 13522, 13533, 13600, 13625, 13692, 13758, 13769, 13850, 13910, 13941, 14002, 14040, 14085, 14117, 14177, 14238, 14269, 14368, 14415, 14482, 14507, 14567, 14648, 14659, 14747, 14792, 14823] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h10 : ([14884, 14902, 14976, 15036, 15120, 15151, 15211, 15243, 15303, 15371, 15384, 15402, 15468, 15528, 15546, 15620, 15631, 15712, 15730, 15795, 15813, 15887, 15905, 16064, 16161, 16172, 16239, 16313, 16324, 16329, 16405, 16423] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  have h11 : ([16488, 16549, 16580, 16641, 16708, 16732, 16800] : List Code).all
      (fun x => rowMask (factorLists 6).length columns6 (codeDigits x) == 0) = true := by decide +kernel
  exact (appendAllTrue h0 (appendAllTrue h1 (appendAllTrue h2 (appendAllTrue h3 (appendAllTrue h4 (appendAllTrue h5 (appendAllTrue h6 (appendAllTrue h7 (appendAllTrue h8 (appendAllTrue h9 (appendAllTrue h10 h11)))))))))))
theorem cross0_6 : crossOK 0 6 = true := by
  unfold crossOK
  exact crossFromMask cover6 (by rw [columnsEq6]; exact maskCheck0_6)

theorem crossChecks0 : ∀ j : Fin 21, separation 0 j = true → crossOK 0 j = true := by
  intro j
  fin_cases j
  · intro h
    have hf : separation 0 0 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 1 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 2 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 3 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · exact fun _ => cross0_4
  · exact fun _ => cross0_5
  · exact fun _ => cross0_6
  · intro h
    have hf : separation 0 7 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 8 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 9 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 10 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 11 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 12 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 13 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 14 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 15 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 16 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 17 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 18 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 19 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
  · intro h
    have hf : separation 0 20 = false := by decide
    exact False.elim (Bool.false_ne_true (hf.symm.trans h))
#print axioms crossChecks0
end FalsifaiC7.FactorKernel
