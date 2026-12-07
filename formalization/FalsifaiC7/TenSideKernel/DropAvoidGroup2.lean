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

theorem avoid_8444_10219 : listAvoidPair (8444,10219) = true := by
  change (!(((listMask 8444).1 && (listMask 10219).1) ||
    ((listMask 8444).2 && (listMask 10219).2))) = true
  rw [mask_8444, mask_10219] <;> decide

theorem avoid_9632_10219 : listAvoidPair (9632,10219) = true := by
  change (!(((listMask 9632).1 && (listMask 10219).1) ||
    ((listMask 9632).2 && (listMask 10219).2))) = true
  rw [mask_9632, mask_10219] <;> decide

theorem avoid_10436_10219 : listAvoidPair (10436,10219) = true := by
  change (!(((listMask 10436).1 && (listMask 10219).1) ||
    ((listMask 10436).2 && (listMask 10219).2))) = true
  rw [mask_10436, mask_10219] <;> decide

theorem avoid_12887_10219 : listAvoidPair (12887,10219) = true := by
  change (!(((listMask 12887).1 && (listMask 10219).1) ||
    ((listMask 12887).2 && (listMask 10219).2))) = true
  rw [mask_12887, mask_10219] <;> decide

theorem avoid_13239_10219 : listAvoidPair (13239,10219) = false := by
  change (!(((listMask 13239).1 && (listMask 10219).1) ||
    ((listMask 13239).2 && (listMask 10219).2))) = false
  rw [mask_13239, mask_10219] <;> decide

theorem avoid_16124_10219 : listAvoidPair (16124,10219) = true := by
  change (!(((listMask 16124).1 && (listMask 10219).1) ||
    ((listMask 16124).2 && (listMask 10219).2))) = true
  rw [mask_16124, mask_10219] <;> decide

theorem avoid_16175_10219 : listAvoidPair (16175,10219) = false := by
  change (!(((listMask 16175).1 && (listMask 10219).1) ||
    ((listMask 16175).2 && (listMask 10219).2))) = false
  rw [mask_16175, mask_10219] <;> decide

theorem avoid_16388_10219 : listAvoidPair (16388,10219) = false := by
  change (!(((listMask 16388).1 && (listMask 10219).1) ||
    ((listMask 16388).2 && (listMask 10219).2))) = false
  rw [mask_16388, mask_10219] <;> decide

theorem avoid_2385_10436 : listAvoidPair (2385,10436) = true := by
  change (!(((listMask 2385).1 && (listMask 10436).1) ||
    ((listMask 2385).2 && (listMask 10436).2))) = true
  rw [mask_2385, mask_10436] <;> decide

theorem avoid_6494_10436 : listAvoidPair (6494,10436) = false := by
  change (!(((listMask 6494).1 && (listMask 10436).1) ||
    ((listMask 6494).2 && (listMask 10436).2))) = false
  rw [mask_6494, mask_10436] <;> decide

theorem avoid_10219_10436 : listAvoidPair (10219,10436) = true := by
  change (!(((listMask 10219).1 && (listMask 10436).1) ||
    ((listMask 10219).2 && (listMask 10436).2))) = true
  rw [mask_10219, mask_10436] <;> decide

theorem avoid_12864_10436 : listAvoidPair (12864,10436) = true := by
  change (!(((listMask 12864).1 && (listMask 10436).1) ||
    ((listMask 12864).2 && (listMask 10436).2))) = true
  rw [mask_12864, mask_10436] <;> decide

theorem avoid_13358_10436 : listAvoidPair (13358,10436) = true := by
  change (!(((listMask 13358).1 && (listMask 10436).1) ||
    ((listMask 13358).2 && (listMask 10436).2))) = true
  rw [mask_13358, mask_10436] <;> decide

theorem avoid_13425_10436 : listAvoidPair (13425,10436) = true := by
  change (!(((listMask 13425).1 && (listMask 10436).1) ||
    ((listMask 13425).2 && (listMask 10436).2))) = true
  rw [mask_13425, mask_10436] <;> decide

theorem avoid_15643_10436 : listAvoidPair (15643,10436) = false := by
  change (!(((listMask 15643).1 && (listMask 10436).1) ||
    ((listMask 15643).2 && (listMask 10436).2))) = false
  rw [mask_15643, mask_10436] <;> decide

theorem avoid_16204_10436 : listAvoidPair (16204,10436) = true := by
  change (!(((listMask 16204).1 && (listMask 10436).1) ||
    ((listMask 16204).2 && (listMask 10436).2))) = true
  rw [mask_16204, mask_10436] <;> decide

theorem dropChunk8AvoidFlags : dropChunk8.map listAvoidPair = [true, true, true, true, false, true, false, false, true, false, true, true, true, true, false, true] := by
  simp only [dropChunk8, List.map_cons, List.map_nil, avoid_8444_10219, avoid_9632_10219, avoid_10436_10219, avoid_12887_10219, avoid_13239_10219, avoid_16124_10219, avoid_16175_10219, avoid_16388_10219, avoid_2385_10436, avoid_6494_10436, avoid_10219_10436, avoid_12864_10436, avoid_13358_10436, avoid_13425_10436, avoid_15643_10436, avoid_16204_10436]

theorem dropChunk8AvoidCard : (dropChunk8.filter listAvoidPair).length = 11 := by
  rw [exchangeCountFlags, dropChunk8AvoidFlags] <;> decide +kernel

theorem avoid_10079_12277 : listAvoidPair (10079,12277) = false := by
  change (!(((listMask 10079).1 && (listMask 12277).1) ||
    ((listMask 10079).2 && (listMask 12277).2))) = false
  rw [mask_10079, mask_12277] <;> decide

theorem avoid_172_12864 : listAvoidPair (172,12864) = true := by
  change (!(((listMask 172).1 && (listMask 12864).1) ||
    ((listMask 172).2 && (listMask 12864).2))) = true
  rw [mask_172, mask_12864] <;> decide

theorem avoid_1409_12864 : listAvoidPair (1409,12864) = true := by
  change (!(((listMask 1409).1 && (listMask 12864).1) ||
    ((listMask 1409).2 && (listMask 12864).2))) = true
  rw [mask_1409, mask_12864] <;> decide

theorem avoid_1832_12864 : listAvoidPair (1832,12864) = true := by
  change (!(((listMask 1832).1 && (listMask 12864).1) ||
    ((listMask 1832).2 && (listMask 12864).2))) = true
  rw [mask_1832, mask_12864] <;> decide

theorem avoid_2671_12864 : listAvoidPair (2671,12864) = false := by
  change (!(((listMask 2671).1 && (listMask 12864).1) ||
    ((listMask 2671).2 && (listMask 12864).2))) = false
  rw [mask_2671, mask_12864] <;> decide

theorem avoid_3660_12864 : listAvoidPair (3660,12864) = false := by
  change (!(((listMask 3660).1 && (listMask 12864).1) ||
    ((listMask 3660).2 && (listMask 12864).2))) = false
  rw [mask_3660, mask_12864] <;> decide

theorem avoid_5751_12864 : listAvoidPair (5751,12864) = true := by
  change (!(((listMask 5751).1 && (listMask 12864).1) ||
    ((listMask 5751).2 && (listMask 12864).2))) = true
  rw [mask_5751, mask_12864] <;> decide

theorem avoid_6504_12864 : listAvoidPair (6504,12864) = false := by
  change (!(((listMask 6504).1 && (listMask 12864).1) ||
    ((listMask 6504).2 && (listMask 12864).2))) = false
  rw [mask_6504, mask_12864] <;> decide

theorem avoid_7189_12864 : listAvoidPair (7189,12864) = true := by
  change (!(((listMask 7189).1 && (listMask 12864).1) ||
    ((listMask 7189).2 && (listMask 12864).2))) = true
  rw [mask_7189, mask_12864] <;> decide

theorem avoid_8444_12864 : listAvoidPair (8444,12864) = true := by
  change (!(((listMask 8444).1 && (listMask 12864).1) ||
    ((listMask 8444).2 && (listMask 12864).2))) = true
  rw [mask_8444, mask_12864] <;> decide

theorem avoid_9632_12864 : listAvoidPair (9632,12864) = true := by
  change (!(((listMask 9632).1 && (listMask 12864).1) ||
    ((listMask 9632).2 && (listMask 12864).2))) = true
  rw [mask_9632, mask_12864] <;> decide

theorem avoid_10436_12864 : listAvoidPair (10436,12864) = true := by
  change (!(((listMask 10436).1 && (listMask 12864).1) ||
    ((listMask 10436).2 && (listMask 12864).2))) = true
  rw [mask_10436, mask_12864] <;> decide

theorem avoid_12887_12864 : listAvoidPair (12887,12864) = true := by
  change (!(((listMask 12887).1 && (listMask 12864).1) ||
    ((listMask 12887).2 && (listMask 12864).2))) = true
  rw [mask_12887, mask_12864] <;> decide

theorem avoid_13239_12864 : listAvoidPair (13239,12864) = false := by
  change (!(((listMask 13239).1 && (listMask 12864).1) ||
    ((listMask 13239).2 && (listMask 12864).2))) = false
  rw [mask_13239, mask_12864] <;> decide

theorem avoid_16124_12864 : listAvoidPair (16124,12864) = true := by
  change (!(((listMask 16124).1 && (listMask 12864).1) ||
    ((listMask 16124).2 && (listMask 12864).2))) = true
  rw [mask_16124, mask_12864] <;> decide

theorem avoid_16175_12864 : listAvoidPair (16175,12864) = false := by
  change (!(((listMask 16175).1 && (listMask 12864).1) ||
    ((listMask 16175).2 && (listMask 12864).2))) = false
  rw [mask_16175, mask_12864] <;> decide

theorem dropChunk9AvoidFlags : dropChunk9.map listAvoidPair = [false, true, true, true, false, false, true, false, true, true, true, true, true, false, true, false] := by
  simp only [dropChunk9, List.map_cons, List.map_nil, avoid_10079_12277, avoid_172_12864, avoid_1409_12864, avoid_1832_12864, avoid_2671_12864, avoid_3660_12864, avoid_5751_12864, avoid_6504_12864, avoid_7189_12864, avoid_8444_12864, avoid_9632_12864, avoid_10436_12864, avoid_12887_12864, avoid_13239_12864, avoid_16124_12864, avoid_16175_12864]

theorem dropChunk9AvoidCard : (dropChunk9.filter listAvoidPair).length = 10 := by
  rw [exchangeCountFlags, dropChunk9AvoidFlags] <;> decide +kernel

theorem avoid_16388_12864 : listAvoidPair (16388,12864) = false := by
  change (!(((listMask 16388).1 && (listMask 12864).1) ||
    ((listMask 16388).2 && (listMask 12864).2))) = false
  rw [mask_16388, mask_12864] <;> decide

theorem avoid_2385_12887 : listAvoidPair (2385,12887) = true := by
  change (!(((listMask 2385).1 && (listMask 12887).1) ||
    ((listMask 2385).2 && (listMask 12887).2))) = true
  rw [mask_2385, mask_12887] <;> decide

theorem avoid_6494_12887 : listAvoidPair (6494,12887) = false := by
  change (!(((listMask 6494).1 && (listMask 12887).1) ||
    ((listMask 6494).2 && (listMask 12887).2))) = false
  rw [mask_6494, mask_12887] <;> decide

theorem avoid_10219_12887 : listAvoidPair (10219,12887) = true := by
  change (!(((listMask 10219).1 && (listMask 12887).1) ||
    ((listMask 10219).2 && (listMask 12887).2))) = true
  rw [mask_10219, mask_12887] <;> decide

theorem avoid_12864_12887 : listAvoidPair (12864,12887) = true := by
  change (!(((listMask 12864).1 && (listMask 12887).1) ||
    ((listMask 12864).2 && (listMask 12887).2))) = true
  rw [mask_12864, mask_12887] <;> decide

theorem avoid_13358_12887 : listAvoidPair (13358,12887) = true := by
  change (!(((listMask 13358).1 && (listMask 12887).1) ||
    ((listMask 13358).2 && (listMask 12887).2))) = true
  rw [mask_13358, mask_12887] <;> decide

theorem avoid_13425_12887 : listAvoidPair (13425,12887) = true := by
  change (!(((listMask 13425).1 && (listMask 12887).1) ||
    ((listMask 13425).2 && (listMask 12887).2))) = true
  rw [mask_13425, mask_12887] <;> decide

theorem avoid_15643_12887 : listAvoidPair (15643,12887) = false := by
  change (!(((listMask 15643).1 && (listMask 12887).1) ||
    ((listMask 15643).2 && (listMask 12887).2))) = false
  rw [mask_15643, mask_12887] <;> decide

theorem avoid_16204_12887 : listAvoidPair (16204,12887) = true := by
  change (!(((listMask 16204).1 && (listMask 12887).1) ||
    ((listMask 16204).2 && (listMask 12887).2))) = true
  rw [mask_16204, mask_12887] <;> decide

theorem avoid_10079_13158 : listAvoidPair (10079,13158) = false := by
  change (!(((listMask 10079).1 && (listMask 13158).1) ||
    ((listMask 10079).2 && (listMask 13158).2))) = false
  rw [mask_10079, mask_13158] <;> decide

theorem avoid_2385_13239 : listAvoidPair (2385,13239) = false := by
  change (!(((listMask 2385).1 && (listMask 13239).1) ||
    ((listMask 2385).2 && (listMask 13239).2))) = false
  rw [mask_2385, mask_13239] <;> decide

theorem avoid_6494_13239 : listAvoidPair (6494,13239) = false := by
  change (!(((listMask 6494).1 && (listMask 13239).1) ||
    ((listMask 6494).2 && (listMask 13239).2))) = false
  rw [mask_6494, mask_13239] <;> decide

theorem avoid_10219_13239 : listAvoidPair (10219,13239) = false := by
  change (!(((listMask 10219).1 && (listMask 13239).1) ||
    ((listMask 10219).2 && (listMask 13239).2))) = false
  rw [mask_10219, mask_13239] <;> decide

theorem avoid_12864_13239 : listAvoidPair (12864,13239) = false := by
  change (!(((listMask 12864).1 && (listMask 13239).1) ||
    ((listMask 12864).2 && (listMask 13239).2))) = false
  rw [mask_12864, mask_13239] <;> decide

theorem avoid_13358_13239 : listAvoidPair (13358,13239) = false := by
  change (!(((listMask 13358).1 && (listMask 13239).1) ||
    ((listMask 13358).2 && (listMask 13239).2))) = false
  rw [mask_13358, mask_13239] <;> decide

theorem avoid_13425_13239 : listAvoidPair (13425,13239) = false := by
  change (!(((listMask 13425).1 && (listMask 13239).1) ||
    ((listMask 13425).2 && (listMask 13239).2))) = false
  rw [mask_13425, mask_13239] <;> decide

theorem dropChunk10AvoidFlags : dropChunk10.map listAvoidPair = [false, true, false, true, true, true, true, false, true, false, false, false, false, false, false, false] := by
  simp only [dropChunk10, List.map_cons, List.map_nil, avoid_16388_12864, avoid_2385_12887, avoid_6494_12887, avoid_10219_12887, avoid_12864_12887, avoid_13358_12887, avoid_13425_12887, avoid_15643_12887, avoid_16204_12887, avoid_10079_13158, avoid_2385_13239, avoid_6494_13239, avoid_10219_13239, avoid_12864_13239, avoid_13358_13239, avoid_13425_13239]

theorem dropChunk10AvoidCard : (dropChunk10.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, dropChunk10AvoidFlags] <;> decide +kernel

theorem avoid_15643_13239 : listAvoidPair (15643,13239) = false := by
  change (!(((listMask 15643).1 && (listMask 13239).1) ||
    ((listMask 15643).2 && (listMask 13239).2))) = false
  rw [mask_15643, mask_13239] <;> decide

theorem avoid_16204_13239 : listAvoidPair (16204,13239) = false := by
  change (!(((listMask 16204).1 && (listMask 13239).1) ||
    ((listMask 16204).2 && (listMask 13239).2))) = false
  rw [mask_16204, mask_13239] <;> decide

theorem avoid_172_13358 : listAvoidPair (172,13358) = true := by
  change (!(((listMask 172).1 && (listMask 13358).1) ||
    ((listMask 172).2 && (listMask 13358).2))) = true
  rw [mask_172, mask_13358] <;> decide

theorem avoid_1409_13358 : listAvoidPair (1409,13358) = true := by
  change (!(((listMask 1409).1 && (listMask 13358).1) ||
    ((listMask 1409).2 && (listMask 13358).2))) = true
  rw [mask_1409, mask_13358] <;> decide

theorem avoid_1832_13358 : listAvoidPair (1832,13358) = true := by
  change (!(((listMask 1832).1 && (listMask 13358).1) ||
    ((listMask 1832).2 && (listMask 13358).2))) = true
  rw [mask_1832, mask_13358] <;> decide

theorem avoid_2671_13358 : listAvoidPair (2671,13358) = false := by
  change (!(((listMask 2671).1 && (listMask 13358).1) ||
    ((listMask 2671).2 && (listMask 13358).2))) = false
  rw [mask_2671, mask_13358] <;> decide

theorem avoid_3660_13358 : listAvoidPair (3660,13358) = false := by
  change (!(((listMask 3660).1 && (listMask 13358).1) ||
    ((listMask 3660).2 && (listMask 13358).2))) = false
  rw [mask_3660, mask_13358] <;> decide

theorem avoid_5751_13358 : listAvoidPair (5751,13358) = true := by
  change (!(((listMask 5751).1 && (listMask 13358).1) ||
    ((listMask 5751).2 && (listMask 13358).2))) = true
  rw [mask_5751, mask_13358] <;> decide

theorem avoid_6504_13358 : listAvoidPair (6504,13358) = false := by
  change (!(((listMask 6504).1 && (listMask 13358).1) ||
    ((listMask 6504).2 && (listMask 13358).2))) = false
  rw [mask_6504, mask_13358] <;> decide

theorem avoid_7189_13358 : listAvoidPair (7189,13358) = true := by
  change (!(((listMask 7189).1 && (listMask 13358).1) ||
    ((listMask 7189).2 && (listMask 13358).2))) = true
  rw [mask_7189, mask_13358] <;> decide

theorem avoid_8444_13358 : listAvoidPair (8444,13358) = true := by
  change (!(((listMask 8444).1 && (listMask 13358).1) ||
    ((listMask 8444).2 && (listMask 13358).2))) = true
  rw [mask_8444, mask_13358] <;> decide

theorem avoid_9632_13358 : listAvoidPair (9632,13358) = true := by
  change (!(((listMask 9632).1 && (listMask 13358).1) ||
    ((listMask 9632).2 && (listMask 13358).2))) = true
  rw [mask_9632, mask_13358] <;> decide

theorem avoid_10436_13358 : listAvoidPair (10436,13358) = true := by
  change (!(((listMask 10436).1 && (listMask 13358).1) ||
    ((listMask 10436).2 && (listMask 13358).2))) = true
  rw [mask_10436, mask_13358] <;> decide

theorem avoid_12887_13358 : listAvoidPair (12887,13358) = true := by
  change (!(((listMask 12887).1 && (listMask 13358).1) ||
    ((listMask 12887).2 && (listMask 13358).2))) = true
  rw [mask_12887, mask_13358] <;> decide

theorem avoid_13239_13358 : listAvoidPair (13239,13358) = false := by
  change (!(((listMask 13239).1 && (listMask 13358).1) ||
    ((listMask 13239).2 && (listMask 13358).2))) = false
  rw [mask_13239, mask_13358] <;> decide

theorem avoid_16124_13358 : listAvoidPair (16124,13358) = true := by
  change (!(((listMask 16124).1 && (listMask 13358).1) ||
    ((listMask 16124).2 && (listMask 13358).2))) = true
  rw [mask_16124, mask_13358] <;> decide

theorem dropChunk11AvoidFlags : dropChunk11.map listAvoidPair = [false, false, true, true, true, false, false, true, false, true, true, true, true, true, false, true] := by
  simp only [dropChunk11, List.map_cons, List.map_nil, avoid_15643_13239, avoid_16204_13239, avoid_172_13358, avoid_1409_13358, avoid_1832_13358, avoid_2671_13358, avoid_3660_13358, avoid_5751_13358, avoid_6504_13358, avoid_7189_13358, avoid_8444_13358, avoid_9632_13358, avoid_10436_13358, avoid_12887_13358, avoid_13239_13358, avoid_16124_13358]

theorem dropChunk11AvoidCard : (dropChunk11.filter listAvoidPair).length = 10 := by
  rw [exchangeCountFlags, dropChunk11AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
