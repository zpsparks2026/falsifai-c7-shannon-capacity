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

theorem avoid_13358_10429 : listAvoidPair (13358,10429) = true := by
  change (!(((listMask 13358).1 && (listMask 10429).1) ||
    ((listMask 13358).2 && (listMask 10429).2))) = true
  rw [mask_13358, mask_10429] <;> decide

theorem avoid_13425_10429 : listAvoidPair (13425,10429) = true := by
  change (!(((listMask 13425).1 && (listMask 10429).1) ||
    ((listMask 13425).2 && (listMask 10429).2))) = true
  rw [mask_13425, mask_10429] <;> decide

theorem avoid_15643_10429 : listAvoidPair (15643,10429) = false := by
  change (!(((listMask 15643).1 && (listMask 10429).1) ||
    ((listMask 15643).2 && (listMask 10429).2))) = false
  rw [mask_15643, mask_10429] <;> decide

theorem avoid_16204_10429 : listAvoidPair (16204,10429) = true := by
  change (!(((listMask 16204).1 && (listMask 10429).1) ||
    ((listMask 16204).2 && (listMask 10429).2))) = true
  rw [mask_16204, mask_10429] <;> decide

theorem avoid_2385_10845 : listAvoidPair (2385,10845) = true := by
  change (!(((listMask 2385).1 && (listMask 10845).1) ||
    ((listMask 2385).2 && (listMask 10845).2))) = true
  rw [mask_2385, mask_10845] <;> decide

theorem avoid_6494_10845 : listAvoidPair (6494,10845) = false := by
  change (!(((listMask 6494).1 && (listMask 10845).1) ||
    ((listMask 6494).2 && (listMask 10845).2))) = false
  rw [mask_6494, mask_10845] <;> decide

theorem avoid_10219_10845 : listAvoidPair (10219,10845) = true := by
  change (!(((listMask 10219).1 && (listMask 10845).1) ||
    ((listMask 10219).2 && (listMask 10845).2))) = true
  rw [mask_10219, mask_10845] <;> decide

theorem avoid_12864_10845 : listAvoidPair (12864,10845) = true := by
  change (!(((listMask 12864).1 && (listMask 10845).1) ||
    ((listMask 12864).2 && (listMask 10845).2))) = true
  rw [mask_12864, mask_10845] <;> decide

theorem addChunk16AvoidFlags : addChunk16.map listAvoidPair = [true, true, false, true, true, false, true, true] := by
  simp only [addChunk16, List.map_cons, List.map_nil, avoid_13358_10429, avoid_13425_10429, avoid_15643_10429, avoid_16204_10429, avoid_2385_10845, avoid_6494_10845, avoid_10219_10845, avoid_12864_10845]

theorem addChunk16AvoidCard : (addChunk16.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk16AvoidFlags] <;> decide +kernel

theorem avoid_13358_10845 : listAvoidPair (13358,10845) = true := by
  change (!(((listMask 13358).1 && (listMask 10845).1) ||
    ((listMask 13358).2 && (listMask 10845).2))) = true
  rw [mask_13358, mask_10845] <;> decide

theorem avoid_13425_10845 : listAvoidPair (13425,10845) = true := by
  change (!(((listMask 13425).1 && (listMask 10845).1) ||
    ((listMask 13425).2 && (listMask 10845).2))) = true
  rw [mask_13425, mask_10845] <;> decide

theorem avoid_15643_10845 : listAvoidPair (15643,10845) = false := by
  change (!(((listMask 15643).1 && (listMask 10845).1) ||
    ((listMask 15643).2 && (listMask 10845).2))) = false
  rw [mask_15643, mask_10845] <;> decide

theorem avoid_16204_10845 : listAvoidPair (16204,10845) = true := by
  change (!(((listMask 16204).1 && (listMask 10845).1) ||
    ((listMask 16204).2 && (listMask 10845).2))) = true
  rw [mask_16204, mask_10845] <;> decide

theorem avoid_6110_12277 : listAvoidPair (6110,12277) = false := by
  change (!(((listMask 6110).1 && (listMask 12277).1) ||
    ((listMask 6110).2 && (listMask 12277).2))) = false
  rw [mask_6110, mask_12277] <;> decide

theorem avoid_7525_12277 : listAvoidPair (7525,12277) = false := by
  change (!(((listMask 7525).1 && (listMask 12277).1) ||
    ((listMask 7525).2 && (listMask 12277).2))) = false
  rw [mask_7525, mask_12277] <;> decide

theorem avoid_12844_12277 : listAvoidPair (12844,12277) = true := by
  change (!(((listMask 12844).1 && (listMask 12277).1) ||
    ((listMask 12844).2 && (listMask 12277).2))) = true
  rw [mask_12844, mask_12277] <;> decide

theorem avoid_16046_12277 : listAvoidPair (16046,12277) = false := by
  change (!(((listMask 16046).1 && (listMask 12277).1) ||
    ((listMask 16046).2 && (listMask 12277).2))) = false
  rw [mask_16046, mask_12277] <;> decide

theorem addChunk17AvoidFlags : addChunk17.map listAvoidPair = [true, true, false, true, false, false, true, false] := by
  simp only [addChunk17, List.map_cons, List.map_nil, avoid_13358_10845, avoid_13425_10845, avoid_15643_10845, avoid_16204_10845, avoid_6110_12277, avoid_7525_12277, avoid_12844_12277, avoid_16046_12277]

theorem addChunk17AvoidCard : (addChunk17.filter listAvoidPair).length = 4 := by
  rw [exchangeCountFlags, addChunk17AvoidFlags] <;> decide +kernel

theorem avoid_6494_12844 : listAvoidPair (6494,12844) = false := by
  change (!(((listMask 6494).1 && (listMask 12844).1) ||
    ((listMask 6494).2 && (listMask 12844).2))) = false
  rw [mask_6494, mask_12844] <;> decide

theorem avoid_10219_12844 : listAvoidPair (10219,12844) = true := by
  change (!(((listMask 10219).1 && (listMask 12844).1) ||
    ((listMask 10219).2 && (listMask 12844).2))) = true
  rw [mask_10219, mask_12844] <;> decide

theorem avoid_12864_12844 : listAvoidPair (12864,12844) = true := by
  change (!(((listMask 12864).1 && (listMask 12844).1) ||
    ((listMask 12864).2 && (listMask 12844).2))) = true
  rw [mask_12864, mask_12844] <;> decide

theorem avoid_13358_12844 : listAvoidPair (13358,12844) = true := by
  change (!(((listMask 13358).1 && (listMask 12844).1) ||
    ((listMask 13358).2 && (listMask 12844).2))) = true
  rw [mask_13358, mask_12844] <;> decide

theorem avoid_13677_12844 : listAvoidPair (13677,12844) = true := by
  change (!(((listMask 13677).1 && (listMask 12844).1) ||
    ((listMask 13677).2 && (listMask 12844).2))) = true
  rw [mask_13677, mask_12844] <;> decide

theorem avoid_14733_12844 : listAvoidPair (14733,12844) = true := by
  change (!(((listMask 14733).1 && (listMask 12844).1) ||
    ((listMask 14733).2 && (listMask 12844).2))) = true
  rw [mask_14733, mask_12844] <;> decide

theorem avoid_15643_12844 : listAvoidPair (15643,12844) = false := by
  change (!(((listMask 15643).1 && (listMask 12844).1) ||
    ((listMask 15643).2 && (listMask 12844).2))) = false
  rw [mask_15643, mask_12844] <;> decide

theorem avoid_15910_12844 : listAvoidPair (15910,12844) = true := by
  change (!(((listMask 15910).1 && (listMask 12844).1) ||
    ((listMask 15910).2 && (listMask 12844).2))) = true
  rw [mask_15910, mask_12844] <;> decide

theorem addChunk18AvoidFlags : addChunk18.map listAvoidPair = [false, true, true, true, true, true, false, true] := by
  simp only [addChunk18, List.map_cons, List.map_nil, avoid_6494_12844, avoid_10219_12844, avoid_12864_12844, avoid_13358_12844, avoid_13677_12844, avoid_14733_12844, avoid_15643_12844, avoid_15910_12844]

theorem addChunk18AvoidCard : (addChunk18.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk18AvoidFlags] <;> decide +kernel

theorem avoid_221_12864 : listAvoidPair (221,12864) = true := by
  change (!(((listMask 221).1 && (listMask 12864).1) ||
    ((listMask 221).2 && (listMask 12864).2))) = true
  rw [mask_221, mask_12864] <;> decide

theorem avoid_1825_12864 : listAvoidPair (1825,12864) = true := by
  change (!(((listMask 1825).1 && (listMask 12864).1) ||
    ((listMask 1825).2 && (listMask 12864).2))) = true
  rw [mask_1825, mask_12864] <;> decide

theorem avoid_2182_12864 : listAvoidPair (2182,12864) = false := by
  change (!(((listMask 2182).1 && (listMask 12864).1) ||
    ((listMask 2182).2 && (listMask 12864).2))) = false
  rw [mask_2182, mask_12864] <;> decide

theorem avoid_3810_12864 : listAvoidPair (3810,12864) = true := by
  change (!(((listMask 3810).1 && (listMask 12864).1) ||
    ((listMask 3810).2 && (listMask 12864).2))) = true
  rw [mask_3810, mask_12864] <;> decide

theorem avoid_5408_12864 : listAvoidPair (5408,12864) = true := by
  change (!(((listMask 5408).1 && (listMask 12864).1) ||
    ((listMask 5408).2 && (listMask 12864).2))) = true
  rw [mask_5408, mask_12864] <;> decide

theorem avoid_6093_12864 : listAvoidPair (6093,12864) = true := by
  change (!(((listMask 6093).1 && (listMask 12864).1) ||
    ((listMask 6093).2 && (listMask 12864).2))) = true
  rw [mask_6093, mask_12864] <;> decide

theorem avoid_6846_12864 : listAvoidPair (6846,12864) = true := by
  change (!(((listMask 6846).1 && (listMask 12864).1) ||
    ((listMask 6846).2 && (listMask 12864).2))) = true
  rw [mask_6846, mask_12864] <;> decide

theorem avoid_9681_12864 : listAvoidPair (9681,12864) = true := by
  change (!(((listMask 9681).1 && (listMask 12864).1) ||
    ((listMask 9681).2 && (listMask 12864).2))) = true
  rw [mask_9681, mask_12864] <;> decide

theorem addChunk19AvoidFlags : addChunk19.map listAvoidPair = [true, true, false, true, true, true, true, true] := by
  simp only [addChunk19, List.map_cons, List.map_nil, avoid_221_12864, avoid_1825_12864, avoid_2182_12864, avoid_3810_12864, avoid_5408_12864, avoid_6093_12864, avoid_6846_12864, avoid_9681_12864]

theorem addChunk19AvoidCard : (addChunk19.filter listAvoidPair).length = 7 := by
  rw [exchangeCountFlags, addChunk19AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
