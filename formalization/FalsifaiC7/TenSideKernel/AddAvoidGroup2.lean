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

theorem avoid_15685_6093 : listAvoidPair (15685,6093) = false := by
  change (!(((listMask 15685).1 && (listMask 6093).1) ||
    ((listMask 15685).2 && (listMask 6093).2))) = false
  rw [mask_15685, mask_6093] <;> decide

theorem avoid_16204_6093 : listAvoidPair (16204,6093) = true := by
  change (!(((listMask 16204).1 && (listMask 6093).1) ||
    ((listMask 16204).2 && (listMask 6093).2))) = true
  rw [mask_16204, mask_6093] <;> decide

theorem avoid_6494_6110 : listAvoidPair (6494,6110) = true := by
  change (!(((listMask 6494).1 && (listMask 6110).1) ||
    ((listMask 6494).2 && (listMask 6110).2))) = true
  rw [mask_6494, mask_6110] <;> decide

theorem avoid_10219_6110 : listAvoidPair (10219,6110) = false := by
  change (!(((listMask 10219).1 && (listMask 6110).1) ||
    ((listMask 10219).2 && (listMask 6110).2))) = false
  rw [mask_10219, mask_6110] <;> decide

theorem avoid_12864_6110 : listAvoidPair (12864,6110) = false := by
  change (!(((listMask 12864).1 && (listMask 6110).1) ||
    ((listMask 12864).2 && (listMask 6110).2))) = false
  rw [mask_12864, mask_6110] <;> decide

theorem avoid_13358_6110 : listAvoidPair (13358,6110) = false := by
  change (!(((listMask 13358).1 && (listMask 6110).1) ||
    ((listMask 13358).2 && (listMask 6110).2))) = false
  rw [mask_13358, mask_6110] <;> decide

theorem avoid_13677_6110 : listAvoidPair (13677,6110) = false := by
  change (!(((listMask 13677).1 && (listMask 6110).1) ||
    ((listMask 13677).2 && (listMask 6110).2))) = false
  rw [mask_13677, mask_6110] <;> decide

theorem avoid_14733_6110 : listAvoidPair (14733,6110) = false := by
  change (!(((listMask 14733).1 && (listMask 6110).1) ||
    ((listMask 14733).2 && (listMask 6110).2))) = false
  rw [mask_14733, mask_6110] <;> decide

theorem addChunk8AvoidFlags : addChunk8.map listAvoidPair = [false, true, true, false, false, false, false, false] := by
  simp only [addChunk8, List.map_cons, List.map_nil, avoid_15685_6093, avoid_16204_6093, avoid_6494_6110, avoid_10219_6110, avoid_12864_6110, avoid_13358_6110, avoid_13677_6110, avoid_14733_6110]

theorem addChunk8AvoidCard : (addChunk8.filter listAvoidPair).length = 2 := by
  rw [exchangeCountFlags, addChunk8AvoidFlags] <;> decide +kernel

theorem avoid_15643_6110 : listAvoidPair (15643,6110) = true := by
  change (!(((listMask 15643).1 && (listMask 6110).1) ||
    ((listMask 15643).2 && (listMask 6110).2))) = true
  rw [mask_15643, mask_6110] <;> decide

theorem avoid_15910_6110 : listAvoidPair (15910,6110) = false := by
  change (!(((listMask 15910).1 && (listMask 6110).1) ||
    ((listMask 15910).2 && (listMask 6110).2))) = false
  rw [mask_15910, mask_6110] <;> decide

theorem avoid_221_6494 : listAvoidPair (221,6494) = false := by
  change (!(((listMask 221).1 && (listMask 6494).1) ||
    ((listMask 221).2 && (listMask 6494).2))) = false
  rw [mask_221, mask_6494] <;> decide

theorem avoid_1825_6494 : listAvoidPair (1825,6494) = false := by
  change (!(((listMask 1825).1 && (listMask 6494).1) ||
    ((listMask 1825).2 && (listMask 6494).2))) = false
  rw [mask_1825, mask_6494] <;> decide

theorem avoid_2182_6494 : listAvoidPair (2182,6494) = false := by
  change (!(((listMask 2182).1 && (listMask 6494).1) ||
    ((listMask 2182).2 && (listMask 6494).2))) = false
  rw [mask_2182, mask_6494] <;> decide

theorem avoid_3810_6494 : listAvoidPair (3810,6494) = false := by
  change (!(((listMask 3810).1 && (listMask 6494).1) ||
    ((listMask 3810).2 && (listMask 6494).2))) = false
  rw [mask_3810, mask_6494] <;> decide

theorem avoid_5408_6494 : listAvoidPair (5408,6494) = false := by
  change (!(((listMask 5408).1 && (listMask 6494).1) ||
    ((listMask 5408).2 && (listMask 6494).2))) = false
  rw [mask_5408, mask_6494] <;> decide

theorem avoid_6093_6494 : listAvoidPair (6093,6494) = false := by
  change (!(((listMask 6093).1 && (listMask 6494).1) ||
    ((listMask 6093).2 && (listMask 6494).2))) = false
  rw [mask_6093, mask_6494] <;> decide

theorem addChunk9AvoidFlags : addChunk9.map listAvoidPair = [true, false, false, false, false, false, false, false] := by
  simp only [addChunk9, List.map_cons, List.map_nil, avoid_15643_6110, avoid_15910_6110, avoid_221_6494, avoid_1825_6494, avoid_2182_6494, avoid_3810_6494, avoid_5408_6494, avoid_6093_6494]

theorem addChunk9AvoidCard : (addChunk9.filter listAvoidPair).length = 1 := by
  rw [exchangeCountFlags, addChunk9AvoidFlags] <;> decide +kernel

theorem avoid_6846_6494 : listAvoidPair (6846,6494) = false := by
  change (!(((listMask 6846).1 && (listMask 6494).1) ||
    ((listMask 6846).2 && (listMask 6494).2))) = false
  rw [mask_6846, mask_6494] <;> decide

theorem avoid_9681_6494 : listAvoidPair (9681,6494) = false := by
  change (!(((listMask 9681).1 && (listMask 6494).1) ||
    ((listMask 9681).2 && (listMask 6494).2))) = false
  rw [mask_9681, mask_6494] <;> decide

theorem avoid_10429_6494 : listAvoidPair (10429,6494) = false := by
  change (!(((listMask 10429).1 && (listMask 6494).1) ||
    ((listMask 10429).2 && (listMask 6494).2))) = false
  rw [mask_10429, mask_6494] <;> decide

theorem avoid_10845_6494 : listAvoidPair (10845,6494) = false := by
  change (!(((listMask 10845).1 && (listMask 6494).1) ||
    ((listMask 10845).2 && (listMask 6494).2))) = false
  rw [mask_10845, mask_6494] <;> decide

theorem avoid_12888_6494 : listAvoidPair (12888,6494) = false := by
  change (!(((listMask 12888).1 && (listMask 6494).1) ||
    ((listMask 12888).2 && (listMask 6494).2))) = false
  rw [mask_12888, mask_6494] <;> decide

theorem avoid_15822_6494 : listAvoidPair (15822,6494) = false := by
  change (!(((listMask 15822).1 && (listMask 6494).1) ||
    ((listMask 15822).2 && (listMask 6494).2))) = false
  rw [mask_15822, mask_6494] <;> decide

theorem avoid_16125_6494 : listAvoidPair (16125,6494) = false := by
  change (!(((listMask 16125).1 && (listMask 6494).1) ||
    ((listMask 16125).2 && (listMask 6494).2))) = false
  rw [mask_16125, mask_6494] <;> decide

theorem avoid_2385_6846 : listAvoidPair (2385,6846) = true := by
  change (!(((listMask 2385).1 && (listMask 6846).1) ||
    ((listMask 2385).2 && (listMask 6846).2))) = true
  rw [mask_2385, mask_6846] <;> decide

theorem addChunk10AvoidFlags : addChunk10.map listAvoidPair = [false, false, false, false, false, false, false, true] := by
  simp only [addChunk10, List.map_cons, List.map_nil, avoid_6846_6494, avoid_9681_6494, avoid_10429_6494, avoid_10845_6494, avoid_12888_6494, avoid_15822_6494, avoid_16125_6494, avoid_2385_6846]

theorem addChunk10AvoidCard : (addChunk10.filter listAvoidPair).length = 1 := by
  rw [exchangeCountFlags, addChunk10AvoidFlags] <;> decide +kernel

theorem avoid_6494_6846 : listAvoidPair (6494,6846) = false := by
  change (!(((listMask 6494).1 && (listMask 6846).1) ||
    ((listMask 6494).2 && (listMask 6846).2))) = false
  rw [mask_6494, mask_6846] <;> decide

theorem avoid_10219_6846 : listAvoidPair (10219,6846) = true := by
  change (!(((listMask 10219).1 && (listMask 6846).1) ||
    ((listMask 10219).2 && (listMask 6846).2))) = true
  rw [mask_10219, mask_6846] <;> decide

theorem avoid_12864_6846 : listAvoidPair (12864,6846) = true := by
  change (!(((listMask 12864).1 && (listMask 6846).1) ||
    ((listMask 12864).2 && (listMask 6846).2))) = true
  rw [mask_12864, mask_6846] <;> decide

theorem avoid_13358_6846 : listAvoidPair (13358,6846) = true := by
  change (!(((listMask 13358).1 && (listMask 6846).1) ||
    ((listMask 13358).2 && (listMask 6846).2))) = true
  rw [mask_13358, mask_6846] <;> decide

theorem avoid_13425_6846 : listAvoidPair (13425,6846) = true := by
  change (!(((listMask 13425).1 && (listMask 6846).1) ||
    ((listMask 13425).2 && (listMask 6846).2))) = true
  rw [mask_13425, mask_6846] <;> decide

theorem avoid_15643_6846 : listAvoidPair (15643,6846) = false := by
  change (!(((listMask 15643).1 && (listMask 6846).1) ||
    ((listMask 15643).2 && (listMask 6846).2))) = false
  rw [mask_15643, mask_6846] <;> decide

theorem avoid_16204_6846 : listAvoidPair (16204,6846) = true := by
  change (!(((listMask 16204).1 && (listMask 6846).1) ||
    ((listMask 16204).2 && (listMask 6846).2))) = true
  rw [mask_16204, mask_6846] <;> decide

theorem avoid_6494_7525 : listAvoidPair (6494,7525) = false := by
  change (!(((listMask 6494).1 && (listMask 7525).1) ||
    ((listMask 6494).2 && (listMask 7525).2))) = false
  rw [mask_6494, mask_7525] <;> decide

theorem addChunk11AvoidFlags : addChunk11.map listAvoidPair = [false, true, true, true, true, false, true, false] := by
  simp only [addChunk11, List.map_cons, List.map_nil, avoid_6494_6846, avoid_10219_6846, avoid_12864_6846, avoid_13358_6846, avoid_13425_6846, avoid_15643_6846, avoid_16204_6846, avoid_6494_7525]

theorem addChunk11AvoidCard : (addChunk11.filter listAvoidPair).length = 5 := by
  rw [exchangeCountFlags, addChunk11AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
