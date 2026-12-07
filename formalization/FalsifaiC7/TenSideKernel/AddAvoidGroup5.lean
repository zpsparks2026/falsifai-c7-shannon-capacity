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

theorem avoid_10429_12864 : listAvoidPair (10429,12864) = true := by
  change (!(((listMask 10429).1 && (listMask 12864).1) ||
    ((listMask 10429).2 && (listMask 12864).2))) = true
  rw [mask_10429, mask_12864] <;> decide

theorem avoid_10845_12864 : listAvoidPair (10845,12864) = true := by
  change (!(((listMask 10845).1 && (listMask 12864).1) ||
    ((listMask 10845).2 && (listMask 12864).2))) = true
  rw [mask_10845, mask_12864] <;> decide

theorem avoid_12888_12864 : listAvoidPair (12888,12864) = true := by
  change (!(((listMask 12888).1 && (listMask 12864).1) ||
    ((listMask 12888).2 && (listMask 12864).2))) = true
  rw [mask_12888, mask_12864] <;> decide

theorem avoid_15822_12864 : listAvoidPair (15822,12864) = false := by
  change (!(((listMask 15822).1 && (listMask 12864).1) ||
    ((listMask 15822).2 && (listMask 12864).2))) = false
  rw [mask_15822, mask_12864] <;> decide

theorem avoid_16125_12864 : listAvoidPair (16125,12864) = true := by
  change (!(((listMask 16125).1 && (listMask 12864).1) ||
    ((listMask 16125).2 && (listMask 12864).2))) = true
  rw [mask_16125, mask_12864] <;> decide

theorem avoid_2385_12888 : listAvoidPair (2385,12888) = true := by
  change (!(((listMask 2385).1 && (listMask 12888).1) ||
    ((listMask 2385).2 && (listMask 12888).2))) = true
  rw [mask_2385, mask_12888] <;> decide

theorem avoid_6494_12888 : listAvoidPair (6494,12888) = false := by
  change (!(((listMask 6494).1 && (listMask 12888).1) ||
    ((listMask 6494).2 && (listMask 12888).2))) = false
  rw [mask_6494, mask_12888] <;> decide

theorem avoid_10219_12888 : listAvoidPair (10219,12888) = true := by
  change (!(((listMask 10219).1 && (listMask 12888).1) ||
    ((listMask 10219).2 && (listMask 12888).2))) = true
  rw [mask_10219, mask_12888] <;> decide

theorem addChunk20AvoidFlags : addChunk20.map listAvoidPair = [true, true, true, false, true, true, false, true] := by
  simp only [addChunk20, List.map_cons, List.map_nil, avoid_10429_12864, avoid_10845_12864, avoid_12888_12864, avoid_15822_12864, avoid_16125_12864, avoid_2385_12888, avoid_6494_12888, avoid_10219_12888]

theorem addChunk20AvoidCard : (addChunk20.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk20AvoidFlags] <;> decide +kernel

theorem avoid_12864_12888 : listAvoidPair (12864,12888) = true := by
  change (!(((listMask 12864).1 && (listMask 12888).1) ||
    ((listMask 12864).2 && (listMask 12888).2))) = true
  rw [mask_12864, mask_12888] <;> decide

theorem avoid_13358_12888 : listAvoidPair (13358,12888) = true := by
  change (!(((listMask 13358).1 && (listMask 12888).1) ||
    ((listMask 13358).2 && (listMask 12888).2))) = true
  rw [mask_13358, mask_12888] <;> decide

theorem avoid_13425_12888 : listAvoidPair (13425,12888) = true := by
  change (!(((listMask 13425).1 && (listMask 12888).1) ||
    ((listMask 13425).2 && (listMask 12888).2))) = true
  rw [mask_13425, mask_12888] <;> decide

theorem avoid_15643_12888 : listAvoidPair (15643,12888) = false := by
  change (!(((listMask 15643).1 && (listMask 12888).1) ||
    ((listMask 15643).2 && (listMask 12888).2))) = false
  rw [mask_15643, mask_12888] <;> decide

theorem avoid_16204_12888 : listAvoidPair (16204,12888) = true := by
  change (!(((listMask 16204).1 && (listMask 12888).1) ||
    ((listMask 16204).2 && (listMask 12888).2))) = true
  rw [mask_16204, mask_12888] <;> decide

theorem avoid_6110_13158 : listAvoidPair (6110,13158) = false := by
  change (!(((listMask 6110).1 && (listMask 13158).1) ||
    ((listMask 6110).2 && (listMask 13158).2))) = false
  rw [mask_6110, mask_13158] <;> decide

theorem avoid_7525_13158 : listAvoidPair (7525,13158) = false := by
  change (!(((listMask 7525).1 && (listMask 13158).1) ||
    ((listMask 7525).2 && (listMask 13158).2))) = false
  rw [mask_7525, mask_13158] <;> decide

theorem avoid_12844_13158 : listAvoidPair (12844,13158) = true := by
  change (!(((listMask 12844).1 && (listMask 13158).1) ||
    ((listMask 12844).2 && (listMask 13158).2))) = true
  rw [mask_12844, mask_13158] <;> decide

theorem addChunk21AvoidFlags : addChunk21.map listAvoidPair = [true, true, true, false, true, false, false, true] := by
  simp only [addChunk21, List.map_cons, List.map_nil, avoid_12864_12888, avoid_13358_12888, avoid_13425_12888, avoid_15643_12888, avoid_16204_12888, avoid_6110_13158, avoid_7525_13158, avoid_12844_13158]

theorem addChunk21AvoidCard : (addChunk21.filter listAvoidPair).length = 5 := by
  rw [exchangeCountFlags, addChunk21AvoidFlags] <;> decide +kernel

theorem avoid_16046_13158 : listAvoidPair (16046,13158) = false := by
  change (!(((listMask 16046).1 && (listMask 13158).1) ||
    ((listMask 16046).2 && (listMask 13158).2))) = false
  rw [mask_16046, mask_13158] <;> decide

theorem avoid_221_13358 : listAvoidPair (221,13358) = true := by
  change (!(((listMask 221).1 && (listMask 13358).1) ||
    ((listMask 221).2 && (listMask 13358).2))) = true
  rw [mask_221, mask_13358] <;> decide

theorem avoid_1825_13358 : listAvoidPair (1825,13358) = true := by
  change (!(((listMask 1825).1 && (listMask 13358).1) ||
    ((listMask 1825).2 && (listMask 13358).2))) = true
  rw [mask_1825, mask_13358] <;> decide

theorem avoid_2182_13358 : listAvoidPair (2182,13358) = false := by
  change (!(((listMask 2182).1 && (listMask 13358).1) ||
    ((listMask 2182).2 && (listMask 13358).2))) = false
  rw [mask_2182, mask_13358] <;> decide

theorem avoid_3810_13358 : listAvoidPair (3810,13358) = true := by
  change (!(((listMask 3810).1 && (listMask 13358).1) ||
    ((listMask 3810).2 && (listMask 13358).2))) = true
  rw [mask_3810, mask_13358] <;> decide

theorem avoid_5408_13358 : listAvoidPair (5408,13358) = true := by
  change (!(((listMask 5408).1 && (listMask 13358).1) ||
    ((listMask 5408).2 && (listMask 13358).2))) = true
  rw [mask_5408, mask_13358] <;> decide

theorem avoid_6093_13358 : listAvoidPair (6093,13358) = true := by
  change (!(((listMask 6093).1 && (listMask 13358).1) ||
    ((listMask 6093).2 && (listMask 13358).2))) = true
  rw [mask_6093, mask_13358] <;> decide

theorem avoid_6846_13358 : listAvoidPair (6846,13358) = true := by
  change (!(((listMask 6846).1 && (listMask 13358).1) ||
    ((listMask 6846).2 && (listMask 13358).2))) = true
  rw [mask_6846, mask_13358] <;> decide

theorem addChunk22AvoidFlags : addChunk22.map listAvoidPair = [false, true, true, false, true, true, true, true] := by
  simp only [addChunk22, List.map_cons, List.map_nil, avoid_16046_13158, avoid_221_13358, avoid_1825_13358, avoid_2182_13358, avoid_3810_13358, avoid_5408_13358, avoid_6093_13358, avoid_6846_13358]

theorem addChunk22AvoidCard : (addChunk22.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk22AvoidFlags] <;> decide +kernel

theorem avoid_9681_13358 : listAvoidPair (9681,13358) = true := by
  change (!(((listMask 9681).1 && (listMask 13358).1) ||
    ((listMask 9681).2 && (listMask 13358).2))) = true
  rw [mask_9681, mask_13358] <;> decide

theorem avoid_10845_13358 : listAvoidPair (10845,13358) = true := by
  change (!(((listMask 10845).1 && (listMask 13358).1) ||
    ((listMask 10845).2 && (listMask 13358).2))) = true
  rw [mask_10845, mask_13358] <;> decide

theorem avoid_12888_13358 : listAvoidPair (12888,13358) = true := by
  change (!(((listMask 12888).1 && (listMask 13358).1) ||
    ((listMask 12888).2 && (listMask 13358).2))) = true
  rw [mask_12888, mask_13358] <;> decide

theorem avoid_15822_13358 : listAvoidPair (15822,13358) = false := by
  change (!(((listMask 15822).1 && (listMask 13358).1) ||
    ((listMask 15822).2 && (listMask 13358).2))) = false
  rw [mask_15822, mask_13358] <;> decide

theorem avoid_16125_13358 : listAvoidPair (16125,13358) = true := by
  change (!(((listMask 16125).1 && (listMask 13358).1) ||
    ((listMask 16125).2 && (listMask 13358).2))) = true
  rw [mask_16125, mask_13358] <;> decide

theorem avoid_6110_13364 : listAvoidPair (6110,13364) = false := by
  change (!(((listMask 6110).1 && (listMask 13364).1) ||
    ((listMask 6110).2 && (listMask 13364).2))) = false
  rw [mask_6110, mask_13364] <;> decide

theorem avoid_7525_13364 : listAvoidPair (7525,13364) = false := by
  change (!(((listMask 7525).1 && (listMask 13364).1) ||
    ((listMask 7525).2 && (listMask 13364).2))) = false
  rw [mask_7525, mask_13364] <;> decide

theorem avoid_10429_13364 : listAvoidPair (10429,13364) = true := by
  change (!(((listMask 10429).1 && (listMask 13364).1) ||
    ((listMask 10429).2 && (listMask 13364).2))) = true
  rw [mask_10429, mask_13364] <;> decide

theorem addChunk23AvoidFlags : addChunk23.map listAvoidPair = [true, true, true, false, true, false, false, true] := by
  simp only [addChunk23, List.map_cons, List.map_nil, avoid_9681_13358, avoid_10845_13358, avoid_12888_13358, avoid_15822_13358, avoid_16125_13358, avoid_6110_13364, avoid_7525_13364, avoid_10429_13364]

theorem addChunk23AvoidCard : (addChunk23.filter listAvoidPair).length = 5 := by
  rw [exchangeCountFlags, addChunk23AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
