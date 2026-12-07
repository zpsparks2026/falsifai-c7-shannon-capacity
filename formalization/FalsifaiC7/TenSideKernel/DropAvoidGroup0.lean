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

theorem avoid_2385_172 : listAvoidPair (2385,172) = true := by
  change (!(((listMask 2385).1 && (listMask 172).1) ||
    ((listMask 2385).2 && (listMask 172).2))) = true
  rw [mask_2385, mask_172] <;> decide

theorem avoid_6494_172 : listAvoidPair (6494,172) = false := by
  change (!(((listMask 6494).1 && (listMask 172).1) ||
    ((listMask 6494).2 && (listMask 172).2))) = false
  rw [mask_6494, mask_172] <;> decide

theorem avoid_10219_172 : listAvoidPair (10219,172) = true := by
  change (!(((listMask 10219).1 && (listMask 172).1) ||
    ((listMask 10219).2 && (listMask 172).2))) = true
  rw [mask_10219, mask_172] <;> decide

theorem avoid_12864_172 : listAvoidPair (12864,172) = true := by
  change (!(((listMask 12864).1 && (listMask 172).1) ||
    ((listMask 12864).2 && (listMask 172).2))) = true
  rw [mask_12864, mask_172] <;> decide

theorem avoid_13358_172 : listAvoidPair (13358,172) = true := by
  change (!(((listMask 13358).1 && (listMask 172).1) ||
    ((listMask 13358).2 && (listMask 172).2))) = true
  rw [mask_13358, mask_172] <;> decide

theorem avoid_13425_172 : listAvoidPair (13425,172) = true := by
  change (!(((listMask 13425).1 && (listMask 172).1) ||
    ((listMask 13425).2 && (listMask 172).2))) = true
  rw [mask_13425, mask_172] <;> decide

theorem avoid_15643_172 : listAvoidPair (15643,172) = false := by
  change (!(((listMask 15643).1 && (listMask 172).1) ||
    ((listMask 15643).2 && (listMask 172).2))) = false
  rw [mask_15643, mask_172] <;> decide

theorem avoid_16204_172 : listAvoidPair (16204,172) = true := by
  change (!(((listMask 16204).1 && (listMask 172).1) ||
    ((listMask 16204).2 && (listMask 172).2))) = true
  rw [mask_16204, mask_172] <;> decide

theorem avoid_2385_1409 : listAvoidPair (2385,1409) = true := by
  change (!(((listMask 2385).1 && (listMask 1409).1) ||
    ((listMask 2385).2 && (listMask 1409).2))) = true
  rw [mask_2385, mask_1409] <;> decide

theorem avoid_6494_1409 : listAvoidPair (6494,1409) = false := by
  change (!(((listMask 6494).1 && (listMask 1409).1) ||
    ((listMask 6494).2 && (listMask 1409).2))) = false
  rw [mask_6494, mask_1409] <;> decide

theorem avoid_10219_1409 : listAvoidPair (10219,1409) = true := by
  change (!(((listMask 10219).1 && (listMask 1409).1) ||
    ((listMask 10219).2 && (listMask 1409).2))) = true
  rw [mask_10219, mask_1409] <;> decide

theorem avoid_12864_1409 : listAvoidPair (12864,1409) = true := by
  change (!(((listMask 12864).1 && (listMask 1409).1) ||
    ((listMask 12864).2 && (listMask 1409).2))) = true
  rw [mask_12864, mask_1409] <;> decide

theorem avoid_13358_1409 : listAvoidPair (13358,1409) = true := by
  change (!(((listMask 13358).1 && (listMask 1409).1) ||
    ((listMask 13358).2 && (listMask 1409).2))) = true
  rw [mask_13358, mask_1409] <;> decide

theorem avoid_13425_1409 : listAvoidPair (13425,1409) = true := by
  change (!(((listMask 13425).1 && (listMask 1409).1) ||
    ((listMask 13425).2 && (listMask 1409).2))) = true
  rw [mask_13425, mask_1409] <;> decide

theorem avoid_15643_1409 : listAvoidPair (15643,1409) = false := by
  change (!(((listMask 15643).1 && (listMask 1409).1) ||
    ((listMask 15643).2 && (listMask 1409).2))) = false
  rw [mask_15643, mask_1409] <;> decide

theorem avoid_16204_1409 : listAvoidPair (16204,1409) = true := by
  change (!(((listMask 16204).1 && (listMask 1409).1) ||
    ((listMask 16204).2 && (listMask 1409).2))) = true
  rw [mask_16204, mask_1409] <;> decide

theorem dropChunk0AvoidFlags : dropChunk0.map listAvoidPair = [true, false, true, true, true, true, false, true, true, false, true, true, true, true, false, true] := by
  simp only [dropChunk0, List.map_cons, List.map_nil, avoid_2385_172, avoid_6494_172, avoid_10219_172, avoid_12864_172, avoid_13358_172, avoid_13425_172, avoid_15643_172, avoid_16204_172, avoid_2385_1409, avoid_6494_1409, avoid_10219_1409, avoid_12864_1409, avoid_13358_1409, avoid_13425_1409, avoid_15643_1409, avoid_16204_1409]

theorem dropChunk0AvoidCard : (dropChunk0.filter listAvoidPair).length = 12 := by
  rw [exchangeCountFlags, dropChunk0AvoidFlags] <;> decide +kernel

theorem avoid_2385_1832 : listAvoidPair (2385,1832) = true := by
  change (!(((listMask 2385).1 && (listMask 1832).1) ||
    ((listMask 2385).2 && (listMask 1832).2))) = true
  rw [mask_2385, mask_1832] <;> decide

theorem avoid_6494_1832 : listAvoidPair (6494,1832) = false := by
  change (!(((listMask 6494).1 && (listMask 1832).1) ||
    ((listMask 6494).2 && (listMask 1832).2))) = false
  rw [mask_6494, mask_1832] <;> decide

theorem avoid_10219_1832 : listAvoidPair (10219,1832) = true := by
  change (!(((listMask 10219).1 && (listMask 1832).1) ||
    ((listMask 10219).2 && (listMask 1832).2))) = true
  rw [mask_10219, mask_1832] <;> decide

theorem avoid_12864_1832 : listAvoidPair (12864,1832) = true := by
  change (!(((listMask 12864).1 && (listMask 1832).1) ||
    ((listMask 12864).2 && (listMask 1832).2))) = true
  rw [mask_12864, mask_1832] <;> decide

theorem avoid_13358_1832 : listAvoidPair (13358,1832) = true := by
  change (!(((listMask 13358).1 && (listMask 1832).1) ||
    ((listMask 13358).2 && (listMask 1832).2))) = true
  rw [mask_13358, mask_1832] <;> decide

theorem avoid_13425_1832 : listAvoidPair (13425,1832) = true := by
  change (!(((listMask 13425).1 && (listMask 1832).1) ||
    ((listMask 13425).2 && (listMask 1832).2))) = true
  rw [mask_13425, mask_1832] <;> decide

theorem avoid_15643_1832 : listAvoidPair (15643,1832) = false := by
  change (!(((listMask 15643).1 && (listMask 1832).1) ||
    ((listMask 15643).2 && (listMask 1832).2))) = false
  rw [mask_15643, mask_1832] <;> decide

theorem avoid_16204_1832 : listAvoidPair (16204,1832) = true := by
  change (!(((listMask 16204).1 && (listMask 1832).1) ||
    ((listMask 16204).2 && (listMask 1832).2))) = true
  rw [mask_16204, mask_1832] <;> decide

theorem avoid_172_2385 : listAvoidPair (172,2385) = true := by
  change (!(((listMask 172).1 && (listMask 2385).1) ||
    ((listMask 172).2 && (listMask 2385).2))) = true
  rw [mask_172, mask_2385] <;> decide

theorem avoid_1409_2385 : listAvoidPair (1409,2385) = true := by
  change (!(((listMask 1409).1 && (listMask 2385).1) ||
    ((listMask 1409).2 && (listMask 2385).2))) = true
  rw [mask_1409, mask_2385] <;> decide

theorem avoid_1832_2385 : listAvoidPair (1832,2385) = true := by
  change (!(((listMask 1832).1 && (listMask 2385).1) ||
    ((listMask 1832).2 && (listMask 2385).2))) = true
  rw [mask_1832, mask_2385] <;> decide

theorem avoid_3660_2385 : listAvoidPair (3660,2385) = false := by
  change (!(((listMask 3660).1 && (listMask 2385).1) ||
    ((listMask 3660).2 && (listMask 2385).2))) = false
  rw [mask_3660, mask_2385] <;> decide

theorem avoid_5751_2385 : listAvoidPair (5751,2385) = true := by
  change (!(((listMask 5751).1 && (listMask 2385).1) ||
    ((listMask 5751).2 && (listMask 2385).2))) = true
  rw [mask_5751, mask_2385] <;> decide

theorem avoid_6504_2385 : listAvoidPair (6504,2385) = false := by
  change (!(((listMask 6504).1 && (listMask 2385).1) ||
    ((listMask 6504).2 && (listMask 2385).2))) = false
  rw [mask_6504, mask_2385] <;> decide

theorem avoid_7189_2385 : listAvoidPair (7189,2385) = true := by
  change (!(((listMask 7189).1 && (listMask 2385).1) ||
    ((listMask 7189).2 && (listMask 2385).2))) = true
  rw [mask_7189, mask_2385] <;> decide

theorem avoid_8444_2385 : listAvoidPair (8444,2385) = true := by
  change (!(((listMask 8444).1 && (listMask 2385).1) ||
    ((listMask 8444).2 && (listMask 2385).2))) = true
  rw [mask_8444, mask_2385] <;> decide

theorem dropChunk1AvoidFlags : dropChunk1.map listAvoidPair = [true, false, true, true, true, true, false, true, true, true, true, false, true, false, true, true] := by
  simp only [dropChunk1, List.map_cons, List.map_nil, avoid_2385_1832, avoid_6494_1832, avoid_10219_1832, avoid_12864_1832, avoid_13358_1832, avoid_13425_1832, avoid_15643_1832, avoid_16204_1832, avoid_172_2385, avoid_1409_2385, avoid_1832_2385, avoid_3660_2385, avoid_5751_2385, avoid_6504_2385, avoid_7189_2385, avoid_8444_2385]

theorem dropChunk1AvoidCard : (dropChunk1.filter listAvoidPair).length = 12 := by
  rw [exchangeCountFlags, dropChunk1AvoidFlags] <;> decide +kernel

theorem avoid_9632_2385 : listAvoidPair (9632,2385) = true := by
  change (!(((listMask 9632).1 && (listMask 2385).1) ||
    ((listMask 9632).2 && (listMask 2385).2))) = true
  rw [mask_9632, mask_2385] <;> decide

theorem avoid_10079_2385 : listAvoidPair (10079,2385) = false := by
  change (!(((listMask 10079).1 && (listMask 2385).1) ||
    ((listMask 10079).2 && (listMask 2385).2))) = false
  rw [mask_10079, mask_2385] <;> decide

theorem avoid_10436_2385 : listAvoidPair (10436,2385) = true := by
  change (!(((listMask 10436).1 && (listMask 2385).1) ||
    ((listMask 10436).2 && (listMask 2385).2))) = true
  rw [mask_10436, mask_2385] <;> decide

theorem avoid_12887_2385 : listAvoidPair (12887,2385) = true := by
  change (!(((listMask 12887).1 && (listMask 2385).1) ||
    ((listMask 12887).2 && (listMask 2385).2))) = true
  rw [mask_12887, mask_2385] <;> decide

theorem avoid_13239_2385 : listAvoidPair (13239,2385) = false := by
  change (!(((listMask 13239).1 && (listMask 2385).1) ||
    ((listMask 13239).2 && (listMask 2385).2))) = false
  rw [mask_13239, mask_2385] <;> decide

theorem avoid_16124_2385 : listAvoidPair (16124,2385) = true := by
  change (!(((listMask 16124).1 && (listMask 2385).1) ||
    ((listMask 16124).2 && (listMask 2385).2))) = true
  rw [mask_16124, mask_2385] <;> decide

theorem avoid_16388_2385 : listAvoidPair (16388,2385) = false := by
  change (!(((listMask 16388).1 && (listMask 2385).1) ||
    ((listMask 16388).2 && (listMask 2385).2))) = false
  rw [mask_16388, mask_2385] <;> decide

theorem avoid_2385_2671 : listAvoidPair (2385,2671) = false := by
  change (!(((listMask 2385).1 && (listMask 2671).1) ||
    ((listMask 2385).2 && (listMask 2671).2))) = false
  rw [mask_2385, mask_2671] <;> decide

theorem avoid_4092_2671 : listAvoidPair (4092,2671) = false := by
  change (!(((listMask 4092).1 && (listMask 2671).1) ||
    ((listMask 4092).2 && (listMask 2671).2))) = false
  rw [mask_4092, mask_2671] <;> decide

theorem avoid_12277_2671 : listAvoidPair (12277,2671) = false := by
  change (!(((listMask 12277).1 && (listMask 2671).1) ||
    ((listMask 12277).2 && (listMask 2671).2))) = false
  rw [mask_12277, mask_2671] <;> decide

theorem avoid_13158_2671 : listAvoidPair (13158,2671) = false := by
  change (!(((listMask 13158).1 && (listMask 2671).1) ||
    ((listMask 13158).2 && (listMask 2671).2))) = false
  rw [mask_13158, mask_2671] <;> decide

theorem avoid_13364_2671 : listAvoidPair (13364,2671) = false := by
  change (!(((listMask 13364).1 && (listMask 2671).1) ||
    ((listMask 13364).2 && (listMask 2671).2))) = false
  rw [mask_13364, mask_2671] <;> decide

theorem avoid_13425_2671 : listAvoidPair (13425,2671) = false := by
  change (!(((listMask 13425).1 && (listMask 2671).1) ||
    ((listMask 13425).2 && (listMask 2671).2))) = false
  rw [mask_13425, mask_2671] <;> decide

theorem avoid_15685_2671 : listAvoidPair (15685,2671) = false := by
  change (!(((listMask 15685).1 && (listMask 2671).1) ||
    ((listMask 15685).2 && (listMask 2671).2))) = false
  rw [mask_15685, mask_2671] <;> decide

theorem avoid_16204_2671 : listAvoidPair (16204,2671) = false := by
  change (!(((listMask 16204).1 && (listMask 2671).1) ||
    ((listMask 16204).2 && (listMask 2671).2))) = false
  rw [mask_16204, mask_2671] <;> decide

theorem avoid_2385_3660 : listAvoidPair (2385,3660) = false := by
  change (!(((listMask 2385).1 && (listMask 3660).1) ||
    ((listMask 2385).2 && (listMask 3660).2))) = false
  rw [mask_2385, mask_3660] <;> decide

theorem dropChunk2AvoidFlags : dropChunk2.map listAvoidPair = [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false] := by
  simp only [dropChunk2, List.map_cons, List.map_nil, avoid_9632_2385, avoid_10079_2385, avoid_10436_2385, avoid_12887_2385, avoid_13239_2385, avoid_16124_2385, avoid_16388_2385, avoid_2385_2671, avoid_4092_2671, avoid_12277_2671, avoid_13158_2671, avoid_13364_2671, avoid_13425_2671, avoid_15685_2671, avoid_16204_2671, avoid_2385_3660]

theorem dropChunk2AvoidCard : (dropChunk2.filter listAvoidPair).length = 4 := by
  rw [exchangeCountFlags, dropChunk2AvoidFlags] <;> decide +kernel

theorem avoid_6494_3660 : listAvoidPair (6494,3660) = false := by
  change (!(((listMask 6494).1 && (listMask 3660).1) ||
    ((listMask 6494).2 && (listMask 3660).2))) = false
  rw [mask_6494, mask_3660] <;> decide

theorem avoid_10219_3660 : listAvoidPair (10219,3660) = false := by
  change (!(((listMask 10219).1 && (listMask 3660).1) ||
    ((listMask 10219).2 && (listMask 3660).2))) = false
  rw [mask_10219, mask_3660] <;> decide

theorem avoid_12864_3660 : listAvoidPair (12864,3660) = false := by
  change (!(((listMask 12864).1 && (listMask 3660).1) ||
    ((listMask 12864).2 && (listMask 3660).2))) = false
  rw [mask_12864, mask_3660] <;> decide

theorem avoid_13358_3660 : listAvoidPair (13358,3660) = false := by
  change (!(((listMask 13358).1 && (listMask 3660).1) ||
    ((listMask 13358).2 && (listMask 3660).2))) = false
  rw [mask_13358, mask_3660] <;> decide

theorem avoid_13425_3660 : listAvoidPair (13425,3660) = false := by
  change (!(((listMask 13425).1 && (listMask 3660).1) ||
    ((listMask 13425).2 && (listMask 3660).2))) = false
  rw [mask_13425, mask_3660] <;> decide

theorem avoid_15643_3660 : listAvoidPair (15643,3660) = false := by
  change (!(((listMask 15643).1 && (listMask 3660).1) ||
    ((listMask 15643).2 && (listMask 3660).2))) = false
  rw [mask_15643, mask_3660] <;> decide

theorem avoid_16204_3660 : listAvoidPair (16204,3660) = false := by
  change (!(((listMask 16204).1 && (listMask 3660).1) ||
    ((listMask 16204).2 && (listMask 3660).2))) = false
  rw [mask_16204, mask_3660] <;> decide

theorem avoid_10079_4092 : listAvoidPair (10079,4092) = false := by
  change (!(((listMask 10079).1 && (listMask 4092).1) ||
    ((listMask 10079).2 && (listMask 4092).2))) = false
  rw [mask_10079, mask_4092] <;> decide

theorem avoid_2385_5751 : listAvoidPair (2385,5751) = true := by
  change (!(((listMask 2385).1 && (listMask 5751).1) ||
    ((listMask 2385).2 && (listMask 5751).2))) = true
  rw [mask_2385, mask_5751] <;> decide

theorem avoid_6494_5751 : listAvoidPair (6494,5751) = false := by
  change (!(((listMask 6494).1 && (listMask 5751).1) ||
    ((listMask 6494).2 && (listMask 5751).2))) = false
  rw [mask_6494, mask_5751] <;> decide

theorem avoid_10219_5751 : listAvoidPair (10219,5751) = true := by
  change (!(((listMask 10219).1 && (listMask 5751).1) ||
    ((listMask 10219).2 && (listMask 5751).2))) = true
  rw [mask_10219, mask_5751] <;> decide

theorem avoid_12864_5751 : listAvoidPair (12864,5751) = true := by
  change (!(((listMask 12864).1 && (listMask 5751).1) ||
    ((listMask 12864).2 && (listMask 5751).2))) = true
  rw [mask_12864, mask_5751] <;> decide

theorem avoid_13358_5751 : listAvoidPair (13358,5751) = true := by
  change (!(((listMask 13358).1 && (listMask 5751).1) ||
    ((listMask 13358).2 && (listMask 5751).2))) = true
  rw [mask_13358, mask_5751] <;> decide

theorem avoid_13425_5751 : listAvoidPair (13425,5751) = true := by
  change (!(((listMask 13425).1 && (listMask 5751).1) ||
    ((listMask 13425).2 && (listMask 5751).2))) = true
  rw [mask_13425, mask_5751] <;> decide

theorem avoid_15643_5751 : listAvoidPair (15643,5751) = false := by
  change (!(((listMask 15643).1 && (listMask 5751).1) ||
    ((listMask 15643).2 && (listMask 5751).2))) = false
  rw [mask_15643, mask_5751] <;> decide

theorem avoid_16204_5751 : listAvoidPair (16204,5751) = true := by
  change (!(((listMask 16204).1 && (listMask 5751).1) ||
    ((listMask 16204).2 && (listMask 5751).2))) = true
  rw [mask_16204, mask_5751] <;> decide

theorem dropChunk3AvoidFlags : dropChunk3.map listAvoidPair = [false, false, false, false, false, false, false, false, true, false, true, true, true, true, false, true] := by
  simp only [dropChunk3, List.map_cons, List.map_nil, avoid_6494_3660, avoid_10219_3660, avoid_12864_3660, avoid_13358_3660, avoid_13425_3660, avoid_15643_3660, avoid_16204_3660, avoid_10079_4092, avoid_2385_5751, avoid_6494_5751, avoid_10219_5751, avoid_12864_5751, avoid_13358_5751, avoid_13425_5751, avoid_15643_5751, avoid_16204_5751]

theorem dropChunk3AvoidCard : (dropChunk3.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, dropChunk3AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
