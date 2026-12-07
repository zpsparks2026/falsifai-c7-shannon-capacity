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

theorem avoid_16175_13358 : listAvoidPair (16175,13358) = false := by
  change (!(((listMask 16175).1 && (listMask 13358).1) ||
    ((listMask 16175).2 && (listMask 13358).2))) = false
  rw [mask_16175, mask_13358] <;> decide

theorem avoid_16388_13358 : listAvoidPair (16388,13358) = false := by
  change (!(((listMask 16388).1 && (listMask 13358).1) ||
    ((listMask 16388).2 && (listMask 13358).2))) = false
  rw [mask_16388, mask_13358] <;> decide

theorem avoid_10079_13364 : listAvoidPair (10079,13364) = false := by
  change (!(((listMask 10079).1 && (listMask 13364).1) ||
    ((listMask 10079).2 && (listMask 13364).2))) = false
  rw [mask_10079, mask_13364] <;> decide

theorem avoid_172_13425 : listAvoidPair (172,13425) = true := by
  change (!(((listMask 172).1 && (listMask 13425).1) ||
    ((listMask 172).2 && (listMask 13425).2))) = true
  rw [mask_172, mask_13425] <;> decide

theorem avoid_1409_13425 : listAvoidPair (1409,13425) = true := by
  change (!(((listMask 1409).1 && (listMask 13425).1) ||
    ((listMask 1409).2 && (listMask 13425).2))) = true
  rw [mask_1409, mask_13425] <;> decide

theorem avoid_1832_13425 : listAvoidPair (1832,13425) = true := by
  change (!(((listMask 1832).1 && (listMask 13425).1) ||
    ((listMask 1832).2 && (listMask 13425).2))) = true
  rw [mask_1832, mask_13425] <;> decide

theorem avoid_3660_13425 : listAvoidPair (3660,13425) = false := by
  change (!(((listMask 3660).1 && (listMask 13425).1) ||
    ((listMask 3660).2 && (listMask 13425).2))) = false
  rw [mask_3660, mask_13425] <;> decide

theorem avoid_5751_13425 : listAvoidPair (5751,13425) = true := by
  change (!(((listMask 5751).1 && (listMask 13425).1) ||
    ((listMask 5751).2 && (listMask 13425).2))) = true
  rw [mask_5751, mask_13425] <;> decide

theorem avoid_6504_13425 : listAvoidPair (6504,13425) = false := by
  change (!(((listMask 6504).1 && (listMask 13425).1) ||
    ((listMask 6504).2 && (listMask 13425).2))) = false
  rw [mask_6504, mask_13425] <;> decide

theorem avoid_7189_13425 : listAvoidPair (7189,13425) = true := by
  change (!(((listMask 7189).1 && (listMask 13425).1) ||
    ((listMask 7189).2 && (listMask 13425).2))) = true
  rw [mask_7189, mask_13425] <;> decide

theorem avoid_8444_13425 : listAvoidPair (8444,13425) = true := by
  change (!(((listMask 8444).1 && (listMask 13425).1) ||
    ((listMask 8444).2 && (listMask 13425).2))) = true
  rw [mask_8444, mask_13425] <;> decide

theorem avoid_9632_13425 : listAvoidPair (9632,13425) = true := by
  change (!(((listMask 9632).1 && (listMask 13425).1) ||
    ((listMask 9632).2 && (listMask 13425).2))) = true
  rw [mask_9632, mask_13425] <;> decide

theorem avoid_10079_13425 : listAvoidPair (10079,13425) = false := by
  change (!(((listMask 10079).1 && (listMask 13425).1) ||
    ((listMask 10079).2 && (listMask 13425).2))) = false
  rw [mask_10079, mask_13425] <;> decide

theorem avoid_10436_13425 : listAvoidPair (10436,13425) = true := by
  change (!(((listMask 10436).1 && (listMask 13425).1) ||
    ((listMask 10436).2 && (listMask 13425).2))) = true
  rw [mask_10436, mask_13425] <;> decide

theorem avoid_12887_13425 : listAvoidPair (12887,13425) = true := by
  change (!(((listMask 12887).1 && (listMask 13425).1) ||
    ((listMask 12887).2 && (listMask 13425).2))) = true
  rw [mask_12887, mask_13425] <;> decide

theorem avoid_13239_13425 : listAvoidPair (13239,13425) = false := by
  change (!(((listMask 13239).1 && (listMask 13425).1) ||
    ((listMask 13239).2 && (listMask 13425).2))) = false
  rw [mask_13239, mask_13425] <;> decide

theorem dropChunk12AvoidFlags : dropChunk12.map listAvoidPair = [false, false, false, true, true, true, false, true, false, true, true, true, false, true, true, false] := by
  simp only [dropChunk12, List.map_cons, List.map_nil, avoid_16175_13358, avoid_16388_13358, avoid_10079_13364, avoid_172_13425, avoid_1409_13425, avoid_1832_13425, avoid_3660_13425, avoid_5751_13425, avoid_6504_13425, avoid_7189_13425, avoid_8444_13425, avoid_9632_13425, avoid_10079_13425, avoid_10436_13425, avoid_12887_13425, avoid_13239_13425]

theorem dropChunk12AvoidCard : (dropChunk12.filter listAvoidPair).length = 9 := by
  rw [exchangeCountFlags, dropChunk12AvoidFlags] <;> decide +kernel

theorem avoid_16124_13425 : listAvoidPair (16124,13425) = true := by
  change (!(((listMask 16124).1 && (listMask 13425).1) ||
    ((listMask 16124).2 && (listMask 13425).2))) = true
  rw [mask_16124, mask_13425] <;> decide

theorem avoid_16388_13425 : listAvoidPair (16388,13425) = false := by
  change (!(((listMask 16388).1 && (listMask 13425).1) ||
    ((listMask 16388).2 && (listMask 13425).2))) = false
  rw [mask_16388, mask_13425] <;> decide

theorem avoid_2671_13677 : listAvoidPair (2671,13677) = false := by
  change (!(((listMask 2671).1 && (listMask 13677).1) ||
    ((listMask 2671).2 && (listMask 13677).2))) = false
  rw [mask_2671, mask_13677] <;> decide

theorem avoid_16175_13677 : listAvoidPair (16175,13677) = false := by
  change (!(((listMask 16175).1 && (listMask 13677).1) ||
    ((listMask 16175).2 && (listMask 13677).2))) = false
  rw [mask_16175, mask_13677] <;> decide

theorem avoid_2671_14733 : listAvoidPair (2671,14733) = false := by
  change (!(((listMask 2671).1 && (listMask 14733).1) ||
    ((listMask 2671).2 && (listMask 14733).2))) = false
  rw [mask_2671, mask_14733] <;> decide

theorem avoid_16175_14733 : listAvoidPair (16175,14733) = false := by
  change (!(((listMask 16175).1 && (listMask 14733).1) ||
    ((listMask 16175).2 && (listMask 14733).2))) = false
  rw [mask_16175, mask_14733] <;> decide

theorem avoid_172_15643 : listAvoidPair (172,15643) = false := by
  change (!(((listMask 172).1 && (listMask 15643).1) ||
    ((listMask 172).2 && (listMask 15643).2))) = false
  rw [mask_172, mask_15643] <;> decide

theorem avoid_1409_15643 : listAvoidPair (1409,15643) = false := by
  change (!(((listMask 1409).1 && (listMask 15643).1) ||
    ((listMask 1409).2 && (listMask 15643).2))) = false
  rw [mask_1409, mask_15643] <;> decide

theorem avoid_1832_15643 : listAvoidPair (1832,15643) = false := by
  change (!(((listMask 1832).1 && (listMask 15643).1) ||
    ((listMask 1832).2 && (listMask 15643).2))) = false
  rw [mask_1832, mask_15643] <;> decide

theorem avoid_2671_15643 : listAvoidPair (2671,15643) = false := by
  change (!(((listMask 2671).1 && (listMask 15643).1) ||
    ((listMask 2671).2 && (listMask 15643).2))) = false
  rw [mask_2671, mask_15643] <;> decide

theorem avoid_3660_15643 : listAvoidPair (3660,15643) = false := by
  change (!(((listMask 3660).1 && (listMask 15643).1) ||
    ((listMask 3660).2 && (listMask 15643).2))) = false
  rw [mask_3660, mask_15643] <;> decide

theorem avoid_5751_15643 : listAvoidPair (5751,15643) = false := by
  change (!(((listMask 5751).1 && (listMask 15643).1) ||
    ((listMask 5751).2 && (listMask 15643).2))) = false
  rw [mask_5751, mask_15643] <;> decide

theorem avoid_6504_15643 : listAvoidPair (6504,15643) = false := by
  change (!(((listMask 6504).1 && (listMask 15643).1) ||
    ((listMask 6504).2 && (listMask 15643).2))) = false
  rw [mask_6504, mask_15643] <;> decide

theorem avoid_7189_15643 : listAvoidPair (7189,15643) = false := by
  change (!(((listMask 7189).1 && (listMask 15643).1) ||
    ((listMask 7189).2 && (listMask 15643).2))) = false
  rw [mask_7189, mask_15643] <;> decide

theorem avoid_8444_15643 : listAvoidPair (8444,15643) = false := by
  change (!(((listMask 8444).1 && (listMask 15643).1) ||
    ((listMask 8444).2 && (listMask 15643).2))) = false
  rw [mask_8444, mask_15643] <;> decide

theorem avoid_9632_15643 : listAvoidPair (9632,15643) = false := by
  change (!(((listMask 9632).1 && (listMask 15643).1) ||
    ((listMask 9632).2 && (listMask 15643).2))) = false
  rw [mask_9632, mask_15643] <;> decide

theorem dropChunk13AvoidFlags : dropChunk13.map listAvoidPair = [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  simp only [dropChunk13, List.map_cons, List.map_nil, avoid_16124_13425, avoid_16388_13425, avoid_2671_13677, avoid_16175_13677, avoid_2671_14733, avoid_16175_14733, avoid_172_15643, avoid_1409_15643, avoid_1832_15643, avoid_2671_15643, avoid_3660_15643, avoid_5751_15643, avoid_6504_15643, avoid_7189_15643, avoid_8444_15643, avoid_9632_15643]

theorem dropChunk13AvoidCard : (dropChunk13.filter listAvoidPair).length = 1 := by
  rw [exchangeCountFlags, dropChunk13AvoidFlags] <;> decide +kernel

theorem avoid_10436_15643 : listAvoidPair (10436,15643) = false := by
  change (!(((listMask 10436).1 && (listMask 15643).1) ||
    ((listMask 10436).2 && (listMask 15643).2))) = false
  rw [mask_10436, mask_15643] <;> decide

theorem avoid_12887_15643 : listAvoidPair (12887,15643) = false := by
  change (!(((listMask 12887).1 && (listMask 15643).1) ||
    ((listMask 12887).2 && (listMask 15643).2))) = false
  rw [mask_12887, mask_15643] <;> decide

theorem avoid_13239_15643 : listAvoidPair (13239,15643) = false := by
  change (!(((listMask 13239).1 && (listMask 15643).1) ||
    ((listMask 13239).2 && (listMask 15643).2))) = false
  rw [mask_13239, mask_15643] <;> decide

theorem avoid_16124_15643 : listAvoidPair (16124,15643) = false := by
  change (!(((listMask 16124).1 && (listMask 15643).1) ||
    ((listMask 16124).2 && (listMask 15643).2))) = false
  rw [mask_16124, mask_15643] <;> decide

theorem avoid_16175_15643 : listAvoidPair (16175,15643) = false := by
  change (!(((listMask 16175).1 && (listMask 15643).1) ||
    ((listMask 16175).2 && (listMask 15643).2))) = false
  rw [mask_16175, mask_15643] <;> decide

theorem avoid_16388_15643 : listAvoidPair (16388,15643) = false := by
  change (!(((listMask 16388).1 && (listMask 15643).1) ||
    ((listMask 16388).2 && (listMask 15643).2))) = false
  rw [mask_16388, mask_15643] <;> decide

theorem avoid_10079_15685 : listAvoidPair (10079,15685) = false := by
  change (!(((listMask 10079).1 && (listMask 15685).1) ||
    ((listMask 10079).2 && (listMask 15685).2))) = false
  rw [mask_10079, mask_15685] <;> decide

theorem avoid_2671_15910 : listAvoidPair (2671,15910) = false := by
  change (!(((listMask 2671).1 && (listMask 15910).1) ||
    ((listMask 2671).2 && (listMask 15910).2))) = false
  rw [mask_2671, mask_15910] <;> decide

theorem avoid_16175_15910 : listAvoidPair (16175,15910) = false := by
  change (!(((listMask 16175).1 && (listMask 15910).1) ||
    ((listMask 16175).2 && (listMask 15910).2))) = false
  rw [mask_16175, mask_15910] <;> decide

theorem avoid_2385_16124 : listAvoidPair (2385,16124) = true := by
  change (!(((listMask 2385).1 && (listMask 16124).1) ||
    ((listMask 2385).2 && (listMask 16124).2))) = true
  rw [mask_2385, mask_16124] <;> decide

theorem avoid_6494_16124 : listAvoidPair (6494,16124) = false := by
  change (!(((listMask 6494).1 && (listMask 16124).1) ||
    ((listMask 6494).2 && (listMask 16124).2))) = false
  rw [mask_6494, mask_16124] <;> decide

theorem avoid_10219_16124 : listAvoidPair (10219,16124) = true := by
  change (!(((listMask 10219).1 && (listMask 16124).1) ||
    ((listMask 10219).2 && (listMask 16124).2))) = true
  rw [mask_10219, mask_16124] <;> decide

theorem avoid_12864_16124 : listAvoidPair (12864,16124) = true := by
  change (!(((listMask 12864).1 && (listMask 16124).1) ||
    ((listMask 12864).2 && (listMask 16124).2))) = true
  rw [mask_12864, mask_16124] <;> decide

theorem avoid_13358_16124 : listAvoidPair (13358,16124) = true := by
  change (!(((listMask 13358).1 && (listMask 16124).1) ||
    ((listMask 13358).2 && (listMask 16124).2))) = true
  rw [mask_13358, mask_16124] <;> decide

theorem avoid_13425_16124 : listAvoidPair (13425,16124) = true := by
  change (!(((listMask 13425).1 && (listMask 16124).1) ||
    ((listMask 13425).2 && (listMask 16124).2))) = true
  rw [mask_13425, mask_16124] <;> decide

theorem avoid_15643_16124 : listAvoidPair (15643,16124) = false := by
  change (!(((listMask 15643).1 && (listMask 16124).1) ||
    ((listMask 15643).2 && (listMask 16124).2))) = false
  rw [mask_15643, mask_16124] <;> decide

theorem dropChunk14AvoidFlags : dropChunk14.map listAvoidPair = [false, false, false, false, false, false, false, false, false, true, false, true, true, true, true, false] := by
  simp only [dropChunk14, List.map_cons, List.map_nil, avoid_10436_15643, avoid_12887_15643, avoid_13239_15643, avoid_16124_15643, avoid_16175_15643, avoid_16388_15643, avoid_10079_15685, avoid_2671_15910, avoid_16175_15910, avoid_2385_16124, avoid_6494_16124, avoid_10219_16124, avoid_12864_16124, avoid_13358_16124, avoid_13425_16124, avoid_15643_16124]

theorem dropChunk14AvoidCard : (dropChunk14.filter listAvoidPair).length = 5 := by
  rw [exchangeCountFlags, dropChunk14AvoidFlags] <;> decide +kernel

theorem avoid_16204_16124 : listAvoidPair (16204,16124) = true := by
  change (!(((listMask 16204).1 && (listMask 16124).1) ||
    ((listMask 16204).2 && (listMask 16124).2))) = true
  rw [mask_16204, mask_16124] <;> decide

theorem avoid_2385_16175 : listAvoidPair (2385,16175) = false := by
  change (!(((listMask 2385).1 && (listMask 16175).1) ||
    ((listMask 2385).2 && (listMask 16175).2))) = false
  rw [mask_2385, mask_16175] <;> decide

theorem avoid_4092_16175 : listAvoidPair (4092,16175) = false := by
  change (!(((listMask 4092).1 && (listMask 16175).1) ||
    ((listMask 4092).2 && (listMask 16175).2))) = false
  rw [mask_4092, mask_16175] <;> decide

theorem avoid_12277_16175 : listAvoidPair (12277,16175) = false := by
  change (!(((listMask 12277).1 && (listMask 16175).1) ||
    ((listMask 12277).2 && (listMask 16175).2))) = false
  rw [mask_12277, mask_16175] <;> decide

theorem avoid_13158_16175 : listAvoidPair (13158,16175) = false := by
  change (!(((listMask 13158).1 && (listMask 16175).1) ||
    ((listMask 13158).2 && (listMask 16175).2))) = false
  rw [mask_13158, mask_16175] <;> decide

theorem avoid_13364_16175 : listAvoidPair (13364,16175) = false := by
  change (!(((listMask 13364).1 && (listMask 16175).1) ||
    ((listMask 13364).2 && (listMask 16175).2))) = false
  rw [mask_13364, mask_16175] <;> decide

theorem avoid_13425_16175 : listAvoidPair (13425,16175) = false := by
  change (!(((listMask 13425).1 && (listMask 16175).1) ||
    ((listMask 13425).2 && (listMask 16175).2))) = false
  rw [mask_13425, mask_16175] <;> decide

theorem avoid_15685_16175 : listAvoidPair (15685,16175) = false := by
  change (!(((listMask 15685).1 && (listMask 16175).1) ||
    ((listMask 15685).2 && (listMask 16175).2))) = false
  rw [mask_15685, mask_16175] <;> decide

theorem avoid_16204_16175 : listAvoidPair (16204,16175) = false := by
  change (!(((listMask 16204).1 && (listMask 16175).1) ||
    ((listMask 16204).2 && (listMask 16175).2))) = false
  rw [mask_16204, mask_16175] <;> decide

theorem avoid_172_16204 : listAvoidPair (172,16204) = true := by
  change (!(((listMask 172).1 && (listMask 16204).1) ||
    ((listMask 172).2 && (listMask 16204).2))) = true
  rw [mask_172, mask_16204] <;> decide

theorem avoid_1409_16204 : listAvoidPair (1409,16204) = true := by
  change (!(((listMask 1409).1 && (listMask 16204).1) ||
    ((listMask 1409).2 && (listMask 16204).2))) = true
  rw [mask_1409, mask_16204] <;> decide

theorem avoid_1832_16204 : listAvoidPair (1832,16204) = true := by
  change (!(((listMask 1832).1 && (listMask 16204).1) ||
    ((listMask 1832).2 && (listMask 16204).2))) = true
  rw [mask_1832, mask_16204] <;> decide

theorem avoid_3660_16204 : listAvoidPair (3660,16204) = false := by
  change (!(((listMask 3660).1 && (listMask 16204).1) ||
    ((listMask 3660).2 && (listMask 16204).2))) = false
  rw [mask_3660, mask_16204] <;> decide

theorem avoid_5751_16204 : listAvoidPair (5751,16204) = true := by
  change (!(((listMask 5751).1 && (listMask 16204).1) ||
    ((listMask 5751).2 && (listMask 16204).2))) = true
  rw [mask_5751, mask_16204] <;> decide

theorem avoid_6504_16204 : listAvoidPair (6504,16204) = false := by
  change (!(((listMask 6504).1 && (listMask 16204).1) ||
    ((listMask 6504).2 && (listMask 16204).2))) = false
  rw [mask_6504, mask_16204] <;> decide

theorem avoid_7189_16204 : listAvoidPair (7189,16204) = true := by
  change (!(((listMask 7189).1 && (listMask 16204).1) ||
    ((listMask 7189).2 && (listMask 16204).2))) = true
  rw [mask_7189, mask_16204] <;> decide

theorem dropChunk15AvoidFlags : dropChunk15.map listAvoidPair = [true, false, false, false, false, false, false, false, false, true, true, true, false, true, false, true] := by
  simp only [dropChunk15, List.map_cons, List.map_nil, avoid_16204_16124, avoid_2385_16175, avoid_4092_16175, avoid_12277_16175, avoid_13158_16175, avoid_13364_16175, avoid_13425_16175, avoid_15685_16175, avoid_16204_16175, avoid_172_16204, avoid_1409_16204, avoid_1832_16204, avoid_3660_16204, avoid_5751_16204, avoid_6504_16204, avoid_7189_16204]

theorem dropChunk15AvoidCard : (dropChunk15.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, dropChunk15AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
