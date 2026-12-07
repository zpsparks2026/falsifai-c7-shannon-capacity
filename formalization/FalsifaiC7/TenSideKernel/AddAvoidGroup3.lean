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

theorem avoid_10219_7525 : listAvoidPair (10219,7525) = false := by
  change (!(((listMask 10219).1 && (listMask 7525).1) ||
    ((listMask 10219).2 && (listMask 7525).2))) = false
  rw [mask_10219, mask_7525] <;> decide

theorem avoid_12864_7525 : listAvoidPair (12864,7525) = false := by
  change (!(((listMask 12864).1 && (listMask 7525).1) ||
    ((listMask 12864).2 && (listMask 7525).2))) = false
  rw [mask_12864, mask_7525] <;> decide

theorem avoid_13358_7525 : listAvoidPair (13358,7525) = false := by
  change (!(((listMask 13358).1 && (listMask 7525).1) ||
    ((listMask 13358).2 && (listMask 7525).2))) = false
  rw [mask_13358, mask_7525] <;> decide

theorem avoid_13677_7525 : listAvoidPair (13677,7525) = false := by
  change (!(((listMask 13677).1 && (listMask 7525).1) ||
    ((listMask 13677).2 && (listMask 7525).2))) = false
  rw [mask_13677, mask_7525] <;> decide

theorem avoid_14733_7525 : listAvoidPair (14733,7525) = false := by
  change (!(((listMask 14733).1 && (listMask 7525).1) ||
    ((listMask 14733).2 && (listMask 7525).2))) = false
  rw [mask_14733, mask_7525] <;> decide

theorem avoid_15643_7525 : listAvoidPair (15643,7525) = false := by
  change (!(((listMask 15643).1 && (listMask 7525).1) ||
    ((listMask 15643).2 && (listMask 7525).2))) = false
  rw [mask_15643, mask_7525] <;> decide

theorem avoid_15910_7525 : listAvoidPair (15910,7525) = false := by
  change (!(((listMask 15910).1 && (listMask 7525).1) ||
    ((listMask 15910).2 && (listMask 7525).2))) = false
  rw [mask_15910, mask_7525] <;> decide

theorem avoid_2385_9681 : listAvoidPair (2385,9681) = true := by
  change (!(((listMask 2385).1 && (listMask 9681).1) ||
    ((listMask 2385).2 && (listMask 9681).2))) = true
  rw [mask_2385, mask_9681] <;> decide

theorem addChunk12AvoidFlags : addChunk12.map listAvoidPair = [false, false, false, false, false, false, false, true] := by
  simp only [addChunk12, List.map_cons, List.map_nil, avoid_10219_7525, avoid_12864_7525, avoid_13358_7525, avoid_13677_7525, avoid_14733_7525, avoid_15643_7525, avoid_15910_7525, avoid_2385_9681]

theorem addChunk12AvoidCard : (addChunk12.filter listAvoidPair).length = 1 := by
  rw [exchangeCountFlags, addChunk12AvoidFlags] <;> decide +kernel

theorem avoid_6494_9681 : listAvoidPair (6494,9681) = false := by
  change (!(((listMask 6494).1 && (listMask 9681).1) ||
    ((listMask 6494).2 && (listMask 9681).2))) = false
  rw [mask_6494, mask_9681] <;> decide

theorem avoid_10219_9681 : listAvoidPair (10219,9681) = true := by
  change (!(((listMask 10219).1 && (listMask 9681).1) ||
    ((listMask 10219).2 && (listMask 9681).2))) = true
  rw [mask_10219, mask_9681] <;> decide

theorem avoid_12864_9681 : listAvoidPair (12864,9681) = true := by
  change (!(((listMask 12864).1 && (listMask 9681).1) ||
    ((listMask 12864).2 && (listMask 9681).2))) = true
  rw [mask_12864, mask_9681] <;> decide

theorem avoid_13358_9681 : listAvoidPair (13358,9681) = true := by
  change (!(((listMask 13358).1 && (listMask 9681).1) ||
    ((listMask 13358).2 && (listMask 9681).2))) = true
  rw [mask_13358, mask_9681] <;> decide

theorem avoid_13425_9681 : listAvoidPair (13425,9681) = true := by
  change (!(((listMask 13425).1 && (listMask 9681).1) ||
    ((listMask 13425).2 && (listMask 9681).2))) = true
  rw [mask_13425, mask_9681] <;> decide

theorem avoid_15643_9681 : listAvoidPair (15643,9681) = false := by
  change (!(((listMask 15643).1 && (listMask 9681).1) ||
    ((listMask 15643).2 && (listMask 9681).2))) = false
  rw [mask_15643, mask_9681] <;> decide

theorem avoid_16204_9681 : listAvoidPair (16204,9681) = true := by
  change (!(((listMask 16204).1 && (listMask 9681).1) ||
    ((listMask 16204).2 && (listMask 9681).2))) = true
  rw [mask_16204, mask_9681] <;> decide

theorem avoid_221_10219 : listAvoidPair (221,10219) = true := by
  change (!(((listMask 221).1 && (listMask 10219).1) ||
    ((listMask 221).2 && (listMask 10219).2))) = true
  rw [mask_221, mask_10219] <;> decide

theorem addChunk13AvoidFlags : addChunk13.map listAvoidPair = [false, true, true, true, true, false, true, true] := by
  simp only [addChunk13, List.map_cons, List.map_nil, avoid_6494_9681, avoid_10219_9681, avoid_12864_9681, avoid_13358_9681, avoid_13425_9681, avoid_15643_9681, avoid_16204_9681, avoid_221_10219]

theorem addChunk13AvoidCard : (addChunk13.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk13AvoidFlags] <;> decide +kernel

theorem avoid_1825_10219 : listAvoidPair (1825,10219) = true := by
  change (!(((listMask 1825).1 && (listMask 10219).1) ||
    ((listMask 1825).2 && (listMask 10219).2))) = true
  rw [mask_1825, mask_10219] <;> decide

theorem avoid_2182_10219 : listAvoidPair (2182,10219) = false := by
  change (!(((listMask 2182).1 && (listMask 10219).1) ||
    ((listMask 2182).2 && (listMask 10219).2))) = false
  rw [mask_2182, mask_10219] <;> decide

theorem avoid_3810_10219 : listAvoidPair (3810,10219) = true := by
  change (!(((listMask 3810).1 && (listMask 10219).1) ||
    ((listMask 3810).2 && (listMask 10219).2))) = true
  rw [mask_3810, mask_10219] <;> decide

theorem avoid_5408_10219 : listAvoidPair (5408,10219) = true := by
  change (!(((listMask 5408).1 && (listMask 10219).1) ||
    ((listMask 5408).2 && (listMask 10219).2))) = true
  rw [mask_5408, mask_10219] <;> decide

theorem avoid_6093_10219 : listAvoidPair (6093,10219) = true := by
  change (!(((listMask 6093).1 && (listMask 10219).1) ||
    ((listMask 6093).2 && (listMask 10219).2))) = true
  rw [mask_6093, mask_10219] <;> decide

theorem avoid_6846_10219 : listAvoidPair (6846,10219) = true := by
  change (!(((listMask 6846).1 && (listMask 10219).1) ||
    ((listMask 6846).2 && (listMask 10219).2))) = true
  rw [mask_6846, mask_10219] <;> decide

theorem avoid_9681_10219 : listAvoidPair (9681,10219) = true := by
  change (!(((listMask 9681).1 && (listMask 10219).1) ||
    ((listMask 9681).2 && (listMask 10219).2))) = true
  rw [mask_9681, mask_10219] <;> decide

theorem avoid_10429_10219 : listAvoidPair (10429,10219) = true := by
  change (!(((listMask 10429).1 && (listMask 10219).1) ||
    ((listMask 10429).2 && (listMask 10219).2))) = true
  rw [mask_10429, mask_10219] <;> decide

theorem addChunk14AvoidFlags : addChunk14.map listAvoidPair = [true, false, true, true, true, true, true, true] := by
  simp only [addChunk14, List.map_cons, List.map_nil, avoid_1825_10219, avoid_2182_10219, avoid_3810_10219, avoid_5408_10219, avoid_6093_10219, avoid_6846_10219, avoid_9681_10219, avoid_10429_10219]

theorem addChunk14AvoidCard : (addChunk14.filter listAvoidPair).length = 7 := by
  rw [exchangeCountFlags, addChunk14AvoidFlags] <;> decide +kernel

theorem avoid_10845_10219 : listAvoidPair (10845,10219) = true := by
  change (!(((listMask 10845).1 && (listMask 10219).1) ||
    ((listMask 10845).2 && (listMask 10219).2))) = true
  rw [mask_10845, mask_10219] <;> decide

theorem avoid_12888_10219 : listAvoidPair (12888,10219) = true := by
  change (!(((listMask 12888).1 && (listMask 10219).1) ||
    ((listMask 12888).2 && (listMask 10219).2))) = true
  rw [mask_12888, mask_10219] <;> decide

theorem avoid_15822_10219 : listAvoidPair (15822,10219) = false := by
  change (!(((listMask 15822).1 && (listMask 10219).1) ||
    ((listMask 15822).2 && (listMask 10219).2))) = false
  rw [mask_15822, mask_10219] <;> decide

theorem avoid_16125_10219 : listAvoidPair (16125,10219) = true := by
  change (!(((listMask 16125).1 && (listMask 10219).1) ||
    ((listMask 16125).2 && (listMask 10219).2))) = true
  rw [mask_16125, mask_10219] <;> decide

theorem avoid_2385_10429 : listAvoidPair (2385,10429) = true := by
  change (!(((listMask 2385).1 && (listMask 10429).1) ||
    ((listMask 2385).2 && (listMask 10429).2))) = true
  rw [mask_2385, mask_10429] <;> decide

theorem avoid_6494_10429 : listAvoidPair (6494,10429) = false := by
  change (!(((listMask 6494).1 && (listMask 10429).1) ||
    ((listMask 6494).2 && (listMask 10429).2))) = false
  rw [mask_6494, mask_10429] <;> decide

theorem avoid_10219_10429 : listAvoidPair (10219,10429) = true := by
  change (!(((listMask 10219).1 && (listMask 10429).1) ||
    ((listMask 10219).2 && (listMask 10429).2))) = true
  rw [mask_10219, mask_10429] <;> decide

theorem avoid_12864_10429 : listAvoidPair (12864,10429) = true := by
  change (!(((listMask 12864).1 && (listMask 10429).1) ||
    ((listMask 12864).2 && (listMask 10429).2))) = true
  rw [mask_12864, mask_10429] <;> decide

theorem addChunk15AvoidFlags : addChunk15.map listAvoidPair = [true, true, false, true, true, false, true, true] := by
  simp only [addChunk15, List.map_cons, List.map_nil, avoid_10845_10219, avoid_12888_10219, avoid_15822_10219, avoid_16125_10219, avoid_2385_10429, avoid_6494_10429, avoid_10219_10429, avoid_12864_10429]

theorem addChunk15AvoidCard : (addChunk15.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk15AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
