/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled integrated exchange candidate. -/
import FalsifaiC7.TenSideKernel.AvoidMasks

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

-- Avoid normalization of huge concrete sets by a style-only linter.
set_option linter.constructorNameAsVariable false

theorem avoid_172_6494 : listAvoidPair (172,6494) = false := by
  change (!(((listMask 172).1 && (listMask 6494).1) ||
    ((listMask 172).2 && (listMask 6494).2))) = false
  rw [mask_172, mask_6494] <;> decide

theorem avoid_1409_6494 : listAvoidPair (1409,6494) = false := by
  change (!(((listMask 1409).1 && (listMask 6494).1) ||
    ((listMask 1409).2 && (listMask 6494).2))) = false
  rw [mask_1409, mask_6494] <;> decide

theorem avoid_1832_6494 : listAvoidPair (1832,6494) = false := by
  change (!(((listMask 1832).1 && (listMask 6494).1) ||
    ((listMask 1832).2 && (listMask 6494).2))) = false
  rw [mask_1832, mask_6494] <;> decide

theorem avoid_2671_6494 : listAvoidPair (2671,6494) = false := by
  change (!(((listMask 2671).1 && (listMask 6494).1) ||
    ((listMask 2671).2 && (listMask 6494).2))) = false
  rw [mask_2671, mask_6494] <;> decide

theorem avoid_3660_6494 : listAvoidPair (3660,6494) = false := by
  change (!(((listMask 3660).1 && (listMask 6494).1) ||
    ((listMask 3660).2 && (listMask 6494).2))) = false
  rw [mask_3660, mask_6494] <;> decide

theorem avoid_5751_6494 : listAvoidPair (5751,6494) = false := by
  change (!(((listMask 5751).1 && (listMask 6494).1) ||
    ((listMask 5751).2 && (listMask 6494).2))) = false
  rw [mask_5751, mask_6494] <;> decide

theorem avoid_6504_6494 : listAvoidPair (6504,6494) = false := by
  change (!(((listMask 6504).1 && (listMask 6494).1) ||
    ((listMask 6504).2 && (listMask 6494).2))) = false
  rw [mask_6504, mask_6494] <;> decide

theorem avoid_7189_6494 : listAvoidPair (7189,6494) = false := by
  change (!(((listMask 7189).1 && (listMask 6494).1) ||
    ((listMask 7189).2 && (listMask 6494).2))) = false
  rw [mask_7189, mask_6494] <;> decide

theorem avoid_8444_6494 : listAvoidPair (8444,6494) = false := by
  change (!(((listMask 8444).1 && (listMask 6494).1) ||
    ((listMask 8444).2 && (listMask 6494).2))) = false
  rw [mask_8444, mask_6494] <;> decide

theorem avoid_9632_6494 : listAvoidPair (9632,6494) = false := by
  change (!(((listMask 9632).1 && (listMask 6494).1) ||
    ((listMask 9632).2 && (listMask 6494).2))) = false
  rw [mask_9632, mask_6494] <;> decide

theorem avoid_10436_6494 : listAvoidPair (10436,6494) = false := by
  change (!(((listMask 10436).1 && (listMask 6494).1) ||
    ((listMask 10436).2 && (listMask 6494).2))) = false
  rw [mask_10436, mask_6494] <;> decide

theorem avoid_12887_6494 : listAvoidPair (12887,6494) = false := by
  change (!(((listMask 12887).1 && (listMask 6494).1) ||
    ((listMask 12887).2 && (listMask 6494).2))) = false
  rw [mask_12887, mask_6494] <;> decide

theorem avoid_13239_6494 : listAvoidPair (13239,6494) = false := by
  change (!(((listMask 13239).1 && (listMask 6494).1) ||
    ((listMask 13239).2 && (listMask 6494).2))) = false
  rw [mask_13239, mask_6494] <;> decide

theorem avoid_16124_6494 : listAvoidPair (16124,6494) = false := by
  change (!(((listMask 16124).1 && (listMask 6494).1) ||
    ((listMask 16124).2 && (listMask 6494).2))) = false
  rw [mask_16124, mask_6494] <;> decide

theorem avoid_16175_6494 : listAvoidPair (16175,6494) = false := by
  change (!(((listMask 16175).1 && (listMask 6494).1) ||
    ((listMask 16175).2 && (listMask 6494).2))) = false
  rw [mask_16175, mask_6494] <;> decide

theorem avoid_16388_6494 : listAvoidPair (16388,6494) = false := by
  change (!(((listMask 16388).1 && (listMask 6494).1) ||
    ((listMask 16388).2 && (listMask 6494).2))) = false
  rw [mask_16388, mask_6494] <;> decide

theorem dropChunk4AvoidFlags : dropChunk4.map listAvoidPair = [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  simp only [dropChunk4, List.map_cons, List.map_nil, avoid_172_6494, avoid_1409_6494, avoid_1832_6494, avoid_2671_6494, avoid_3660_6494, avoid_5751_6494, avoid_6504_6494, avoid_7189_6494, avoid_8444_6494, avoid_9632_6494, avoid_10436_6494, avoid_12887_6494, avoid_13239_6494, avoid_16124_6494, avoid_16175_6494, avoid_16388_6494]

theorem dropChunk4AvoidCard : (dropChunk4.filter listAvoidPair).length = 0 := by
  rw [exchangeCountFlags, dropChunk4AvoidFlags] <;> decide +kernel

theorem avoid_2385_6504 : listAvoidPair (2385,6504) = false := by
  change (!(((listMask 2385).1 && (listMask 6504).1) ||
    ((listMask 2385).2 && (listMask 6504).2))) = false
  rw [mask_2385, mask_6504] <;> decide

theorem avoid_6494_6504 : listAvoidPair (6494,6504) = false := by
  change (!(((listMask 6494).1 && (listMask 6504).1) ||
    ((listMask 6494).2 && (listMask 6504).2))) = false
  rw [mask_6494, mask_6504] <;> decide

theorem avoid_10219_6504 : listAvoidPair (10219,6504) = false := by
  change (!(((listMask 10219).1 && (listMask 6504).1) ||
    ((listMask 10219).2 && (listMask 6504).2))) = false
  rw [mask_10219, mask_6504] <;> decide

theorem avoid_12864_6504 : listAvoidPair (12864,6504) = false := by
  change (!(((listMask 12864).1 && (listMask 6504).1) ||
    ((listMask 12864).2 && (listMask 6504).2))) = false
  rw [mask_12864, mask_6504] <;> decide

theorem avoid_13358_6504 : listAvoidPair (13358,6504) = false := by
  change (!(((listMask 13358).1 && (listMask 6504).1) ||
    ((listMask 13358).2 && (listMask 6504).2))) = false
  rw [mask_13358, mask_6504] <;> decide

theorem avoid_13425_6504 : listAvoidPair (13425,6504) = false := by
  change (!(((listMask 13425).1 && (listMask 6504).1) ||
    ((listMask 13425).2 && (listMask 6504).2))) = false
  rw [mask_13425, mask_6504] <;> decide

theorem avoid_15643_6504 : listAvoidPair (15643,6504) = false := by
  change (!(((listMask 15643).1 && (listMask 6504).1) ||
    ((listMask 15643).2 && (listMask 6504).2))) = false
  rw [mask_15643, mask_6504] <;> decide

theorem avoid_16204_6504 : listAvoidPair (16204,6504) = false := by
  change (!(((listMask 16204).1 && (listMask 6504).1) ||
    ((listMask 16204).2 && (listMask 6504).2))) = false
  rw [mask_16204, mask_6504] <;> decide

theorem avoid_2385_7189 : listAvoidPair (2385,7189) = true := by
  change (!(((listMask 2385).1 && (listMask 7189).1) ||
    ((listMask 2385).2 && (listMask 7189).2))) = true
  rw [mask_2385, mask_7189] <;> decide

theorem avoid_6494_7189 : listAvoidPair (6494,7189) = false := by
  change (!(((listMask 6494).1 && (listMask 7189).1) ||
    ((listMask 6494).2 && (listMask 7189).2))) = false
  rw [mask_6494, mask_7189] <;> decide

theorem avoid_10219_7189 : listAvoidPair (10219,7189) = true := by
  change (!(((listMask 10219).1 && (listMask 7189).1) ||
    ((listMask 10219).2 && (listMask 7189).2))) = true
  rw [mask_10219, mask_7189] <;> decide

theorem avoid_12864_7189 : listAvoidPair (12864,7189) = true := by
  change (!(((listMask 12864).1 && (listMask 7189).1) ||
    ((listMask 12864).2 && (listMask 7189).2))) = true
  rw [mask_12864, mask_7189] <;> decide

theorem avoid_13358_7189 : listAvoidPair (13358,7189) = true := by
  change (!(((listMask 13358).1 && (listMask 7189).1) ||
    ((listMask 13358).2 && (listMask 7189).2))) = true
  rw [mask_13358, mask_7189] <;> decide

theorem avoid_13425_7189 : listAvoidPair (13425,7189) = true := by
  change (!(((listMask 13425).1 && (listMask 7189).1) ||
    ((listMask 13425).2 && (listMask 7189).2))) = true
  rw [mask_13425, mask_7189] <;> decide

theorem avoid_15643_7189 : listAvoidPair (15643,7189) = false := by
  change (!(((listMask 15643).1 && (listMask 7189).1) ||
    ((listMask 15643).2 && (listMask 7189).2))) = false
  rw [mask_15643, mask_7189] <;> decide

theorem avoid_16204_7189 : listAvoidPair (16204,7189) = true := by
  change (!(((listMask 16204).1 && (listMask 7189).1) ||
    ((listMask 16204).2 && (listMask 7189).2))) = true
  rw [mask_16204, mask_7189] <;> decide

theorem dropChunk5AvoidFlags : dropChunk5.map listAvoidPair = [false, false, false, false, false, false, false, false, true, false, true, true, true, true, false, true] := by
  simp only [dropChunk5, List.map_cons, List.map_nil, avoid_2385_6504, avoid_6494_6504, avoid_10219_6504, avoid_12864_6504, avoid_13358_6504, avoid_13425_6504, avoid_15643_6504, avoid_16204_6504, avoid_2385_7189, avoid_6494_7189, avoid_10219_7189, avoid_12864_7189, avoid_13358_7189, avoid_13425_7189, avoid_15643_7189, avoid_16204_7189]

theorem dropChunk5AvoidCard : (dropChunk5.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, dropChunk5AvoidFlags] <;> decide +kernel

theorem avoid_2385_8444 : listAvoidPair (2385,8444) = true := by
  change (!(((listMask 2385).1 && (listMask 8444).1) ||
    ((listMask 2385).2 && (listMask 8444).2))) = true
  rw [mask_2385, mask_8444] <;> decide

theorem avoid_6494_8444 : listAvoidPair (6494,8444) = false := by
  change (!(((listMask 6494).1 && (listMask 8444).1) ||
    ((listMask 6494).2 && (listMask 8444).2))) = false
  rw [mask_6494, mask_8444] <;> decide

theorem avoid_10219_8444 : listAvoidPair (10219,8444) = true := by
  change (!(((listMask 10219).1 && (listMask 8444).1) ||
    ((listMask 10219).2 && (listMask 8444).2))) = true
  rw [mask_10219, mask_8444] <;> decide

theorem avoid_12864_8444 : listAvoidPair (12864,8444) = true := by
  change (!(((listMask 12864).1 && (listMask 8444).1) ||
    ((listMask 12864).2 && (listMask 8444).2))) = true
  rw [mask_12864, mask_8444] <;> decide

theorem avoid_13358_8444 : listAvoidPair (13358,8444) = true := by
  change (!(((listMask 13358).1 && (listMask 8444).1) ||
    ((listMask 13358).2 && (listMask 8444).2))) = true
  rw [mask_13358, mask_8444] <;> decide

theorem avoid_13425_8444 : listAvoidPair (13425,8444) = true := by
  change (!(((listMask 13425).1 && (listMask 8444).1) ||
    ((listMask 13425).2 && (listMask 8444).2))) = true
  rw [mask_13425, mask_8444] <;> decide

theorem avoid_15643_8444 : listAvoidPair (15643,8444) = false := by
  change (!(((listMask 15643).1 && (listMask 8444).1) ||
    ((listMask 15643).2 && (listMask 8444).2))) = false
  rw [mask_15643, mask_8444] <;> decide

theorem avoid_16204_8444 : listAvoidPair (16204,8444) = true := by
  change (!(((listMask 16204).1 && (listMask 8444).1) ||
    ((listMask 16204).2 && (listMask 8444).2))) = true
  rw [mask_16204, mask_8444] <;> decide

theorem avoid_2385_9632 : listAvoidPair (2385,9632) = true := by
  change (!(((listMask 2385).1 && (listMask 9632).1) ||
    ((listMask 2385).2 && (listMask 9632).2))) = true
  rw [mask_2385, mask_9632] <;> decide

theorem avoid_6494_9632 : listAvoidPair (6494,9632) = false := by
  change (!(((listMask 6494).1 && (listMask 9632).1) ||
    ((listMask 6494).2 && (listMask 9632).2))) = false
  rw [mask_6494, mask_9632] <;> decide

theorem avoid_10219_9632 : listAvoidPair (10219,9632) = true := by
  change (!(((listMask 10219).1 && (listMask 9632).1) ||
    ((listMask 10219).2 && (listMask 9632).2))) = true
  rw [mask_10219, mask_9632] <;> decide

theorem avoid_12864_9632 : listAvoidPair (12864,9632) = true := by
  change (!(((listMask 12864).1 && (listMask 9632).1) ||
    ((listMask 12864).2 && (listMask 9632).2))) = true
  rw [mask_12864, mask_9632] <;> decide

theorem avoid_13358_9632 : listAvoidPair (13358,9632) = true := by
  change (!(((listMask 13358).1 && (listMask 9632).1) ||
    ((listMask 13358).2 && (listMask 9632).2))) = true
  rw [mask_13358, mask_9632] <;> decide

theorem avoid_13425_9632 : listAvoidPair (13425,9632) = true := by
  change (!(((listMask 13425).1 && (listMask 9632).1) ||
    ((listMask 13425).2 && (listMask 9632).2))) = true
  rw [mask_13425, mask_9632] <;> decide

theorem avoid_15643_9632 : listAvoidPair (15643,9632) = false := by
  change (!(((listMask 15643).1 && (listMask 9632).1) ||
    ((listMask 15643).2 && (listMask 9632).2))) = false
  rw [mask_15643, mask_9632] <;> decide

theorem avoid_16204_9632 : listAvoidPair (16204,9632) = true := by
  change (!(((listMask 16204).1 && (listMask 9632).1) ||
    ((listMask 16204).2 && (listMask 9632).2))) = true
  rw [mask_16204, mask_9632] <;> decide

theorem dropChunk6AvoidFlags : dropChunk6.map listAvoidPair = [true, false, true, true, true, true, false, true, true, false, true, true, true, true, false, true] := by
  simp only [dropChunk6, List.map_cons, List.map_nil, avoid_2385_8444, avoid_6494_8444, avoid_10219_8444, avoid_12864_8444, avoid_13358_8444, avoid_13425_8444, avoid_15643_8444, avoid_16204_8444, avoid_2385_9632, avoid_6494_9632, avoid_10219_9632, avoid_12864_9632, avoid_13358_9632, avoid_13425_9632, avoid_15643_9632, avoid_16204_9632]

theorem dropChunk6AvoidCard : (dropChunk6.filter listAvoidPair).length = 12 := by
  rw [exchangeCountFlags, dropChunk6AvoidFlags] <;> decide +kernel

theorem avoid_6494_10079 : listAvoidPair (6494,10079) = false := by
  change (!(((listMask 6494).1 && (listMask 10079).1) ||
    ((listMask 6494).2 && (listMask 10079).2))) = false
  rw [mask_6494, mask_10079] <;> decide

theorem avoid_10219_10079 : listAvoidPair (10219,10079) = false := by
  change (!(((listMask 10219).1 && (listMask 10079).1) ||
    ((listMask 10219).2 && (listMask 10079).2))) = false
  rw [mask_10219, mask_10079] <;> decide

theorem avoid_12864_10079 : listAvoidPair (12864,10079) = false := by
  change (!(((listMask 12864).1 && (listMask 10079).1) ||
    ((listMask 12864).2 && (listMask 10079).2))) = false
  rw [mask_12864, mask_10079] <;> decide

theorem avoid_13358_10079 : listAvoidPair (13358,10079) = false := by
  change (!(((listMask 13358).1 && (listMask 10079).1) ||
    ((listMask 13358).2 && (listMask 10079).2))) = false
  rw [mask_13358, mask_10079] <;> decide

theorem avoid_13677_10079 : listAvoidPair (13677,10079) = false := by
  change (!(((listMask 13677).1 && (listMask 10079).1) ||
    ((listMask 13677).2 && (listMask 10079).2))) = false
  rw [mask_13677, mask_10079] <;> decide

theorem avoid_14733_10079 : listAvoidPair (14733,10079) = false := by
  change (!(((listMask 14733).1 && (listMask 10079).1) ||
    ((listMask 14733).2 && (listMask 10079).2))) = false
  rw [mask_14733, mask_10079] <;> decide

theorem avoid_15643_10079 : listAvoidPair (15643,10079) = false := by
  change (!(((listMask 15643).1 && (listMask 10079).1) ||
    ((listMask 15643).2 && (listMask 10079).2))) = false
  rw [mask_15643, mask_10079] <;> decide

theorem avoid_15910_10079 : listAvoidPair (15910,10079) = false := by
  change (!(((listMask 15910).1 && (listMask 10079).1) ||
    ((listMask 15910).2 && (listMask 10079).2))) = false
  rw [mask_15910, mask_10079] <;> decide

theorem avoid_172_10219 : listAvoidPair (172,10219) = true := by
  change (!(((listMask 172).1 && (listMask 10219).1) ||
    ((listMask 172).2 && (listMask 10219).2))) = true
  rw [mask_172, mask_10219] <;> decide

theorem avoid_1409_10219 : listAvoidPair (1409,10219) = true := by
  change (!(((listMask 1409).1 && (listMask 10219).1) ||
    ((listMask 1409).2 && (listMask 10219).2))) = true
  rw [mask_1409, mask_10219] <;> decide

theorem avoid_1832_10219 : listAvoidPair (1832,10219) = true := by
  change (!(((listMask 1832).1 && (listMask 10219).1) ||
    ((listMask 1832).2 && (listMask 10219).2))) = true
  rw [mask_1832, mask_10219] <;> decide

theorem avoid_2671_10219 : listAvoidPair (2671,10219) = false := by
  change (!(((listMask 2671).1 && (listMask 10219).1) ||
    ((listMask 2671).2 && (listMask 10219).2))) = false
  rw [mask_2671, mask_10219] <;> decide

theorem avoid_3660_10219 : listAvoidPair (3660,10219) = false := by
  change (!(((listMask 3660).1 && (listMask 10219).1) ||
    ((listMask 3660).2 && (listMask 10219).2))) = false
  rw [mask_3660, mask_10219] <;> decide

theorem avoid_5751_10219 : listAvoidPair (5751,10219) = true := by
  change (!(((listMask 5751).1 && (listMask 10219).1) ||
    ((listMask 5751).2 && (listMask 10219).2))) = true
  rw [mask_5751, mask_10219] <;> decide

theorem avoid_6504_10219 : listAvoidPair (6504,10219) = false := by
  change (!(((listMask 6504).1 && (listMask 10219).1) ||
    ((listMask 6504).2 && (listMask 10219).2))) = false
  rw [mask_6504, mask_10219] <;> decide

theorem avoid_7189_10219 : listAvoidPair (7189,10219) = true := by
  change (!(((listMask 7189).1 && (listMask 10219).1) ||
    ((listMask 7189).2 && (listMask 10219).2))) = true
  rw [mask_7189, mask_10219] <;> decide

theorem dropChunk7AvoidFlags : dropChunk7.map listAvoidPair = [false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, true] := by
  simp only [dropChunk7, List.map_cons, List.map_nil, avoid_6494_10079, avoid_10219_10079, avoid_12864_10079, avoid_13358_10079, avoid_13677_10079, avoid_14733_10079, avoid_15643_10079, avoid_15910_10079, avoid_172_10219, avoid_1409_10219, avoid_1832_10219, avoid_2671_10219, avoid_3660_10219, avoid_5751_10219, avoid_6504_10219, avoid_7189_10219]

theorem dropChunk7AvoidCard : (dropChunk7.filter listAvoidPair).length = 5 := by
  rw [exchangeCountFlags, dropChunk7AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
