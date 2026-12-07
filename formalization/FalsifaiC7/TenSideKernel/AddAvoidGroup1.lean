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

theorem avoid_10429_2385 : listAvoidPair (10429,2385) = true := by
  change (!(((listMask 10429).1 && (listMask 2385).1) ||
    ((listMask 10429).2 && (listMask 2385).2))) = true
  rw [mask_10429, mask_2385] <;> decide

theorem avoid_10845_2385 : listAvoidPair (10845,2385) = true := by
  change (!(((listMask 10845).1 && (listMask 2385).1) ||
    ((listMask 10845).2 && (listMask 2385).2))) = true
  rw [mask_10845, mask_2385] <;> decide

theorem avoid_12844_2385 : listAvoidPair (12844,2385) = true := by
  change (!(((listMask 12844).1 && (listMask 2385).1) ||
    ((listMask 12844).2 && (listMask 2385).2))) = true
  rw [mask_12844, mask_2385] <;> decide

theorem avoid_12888_2385 : listAvoidPair (12888,2385) = true := by
  change (!(((listMask 12888).1 && (listMask 2385).1) ||
    ((listMask 12888).2 && (listMask 2385).2))) = true
  rw [mask_12888, mask_2385] <;> decide

theorem avoid_16046_2385 : listAvoidPair (16046,2385) = false := by
  change (!(((listMask 16046).1 && (listMask 2385).1) ||
    ((listMask 16046).2 && (listMask 2385).2))) = false
  rw [mask_16046, mask_2385] <;> decide

theorem avoid_16125_2385 : listAvoidPair (16125,2385) = true := by
  change (!(((listMask 16125).1 && (listMask 2385).1) ||
    ((listMask 16125).2 && (listMask 2385).2))) = true
  rw [mask_16125, mask_2385] <;> decide

theorem avoid_2385_3810 : listAvoidPair (2385,3810) = true := by
  change (!(((listMask 2385).1 && (listMask 3810).1) ||
    ((listMask 2385).2 && (listMask 3810).2))) = true
  rw [mask_2385, mask_3810] <;> decide

theorem avoid_6494_3810 : listAvoidPair (6494,3810) = false := by
  change (!(((listMask 6494).1 && (listMask 3810).1) ||
    ((listMask 6494).2 && (listMask 3810).2))) = false
  rw [mask_6494, mask_3810] <;> decide

theorem addChunk4AvoidFlags : addChunk4.map listAvoidPair = [true, true, true, true, false, true, true, false] := by
  simp only [addChunk4, List.map_cons, List.map_nil, avoid_10429_2385, avoid_10845_2385, avoid_12844_2385, avoid_12888_2385, avoid_16046_2385, avoid_16125_2385, avoid_2385_3810, avoid_6494_3810]

theorem addChunk4AvoidCard : (addChunk4.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk4AvoidFlags] <;> decide +kernel

theorem avoid_10219_3810 : listAvoidPair (10219,3810) = true := by
  change (!(((listMask 10219).1 && (listMask 3810).1) ||
    ((listMask 10219).2 && (listMask 3810).2))) = true
  rw [mask_10219, mask_3810] <;> decide

theorem avoid_12864_3810 : listAvoidPair (12864,3810) = true := by
  change (!(((listMask 12864).1 && (listMask 3810).1) ||
    ((listMask 12864).2 && (listMask 3810).2))) = true
  rw [mask_12864, mask_3810] <;> decide

theorem avoid_13358_3810 : listAvoidPair (13358,3810) = true := by
  change (!(((listMask 13358).1 && (listMask 3810).1) ||
    ((listMask 13358).2 && (listMask 3810).2))) = true
  rw [mask_13358, mask_3810] <;> decide

theorem avoid_13425_3810 : listAvoidPair (13425,3810) = true := by
  change (!(((listMask 13425).1 && (listMask 3810).1) ||
    ((listMask 13425).2 && (listMask 3810).2))) = true
  rw [mask_13425, mask_3810] <;> decide

theorem avoid_15685_3810 : listAvoidPair (15685,3810) = false := by
  change (!(((listMask 15685).1 && (listMask 3810).1) ||
    ((listMask 15685).2 && (listMask 3810).2))) = false
  rw [mask_15685, mask_3810] <;> decide

theorem avoid_16204_3810 : listAvoidPair (16204,3810) = true := by
  change (!(((listMask 16204).1 && (listMask 3810).1) ||
    ((listMask 16204).2 && (listMask 3810).2))) = true
  rw [mask_16204, mask_3810] <;> decide

theorem avoid_6110_4092 : listAvoidPair (6110,4092) = true := by
  change (!(((listMask 6110).1 && (listMask 4092).1) ||
    ((listMask 6110).2 && (listMask 4092).2))) = true
  rw [mask_6110, mask_4092] <;> decide

theorem avoid_7525_4092 : listAvoidPair (7525,4092) = false := by
  change (!(((listMask 7525).1 && (listMask 4092).1) ||
    ((listMask 7525).2 && (listMask 4092).2))) = false
  rw [mask_7525, mask_4092] <;> decide

theorem addChunk5AvoidFlags : addChunk5.map listAvoidPair = [true, true, true, true, false, true, true, false] := by
  simp only [addChunk5, List.map_cons, List.map_nil, avoid_10219_3810, avoid_12864_3810, avoid_13358_3810, avoid_13425_3810, avoid_15685_3810, avoid_16204_3810, avoid_6110_4092, avoid_7525_4092]

theorem addChunk5AvoidCard : (addChunk5.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk5AvoidFlags] <;> decide +kernel

theorem avoid_12844_4092 : listAvoidPair (12844,4092) = false := by
  change (!(((listMask 12844).1 && (listMask 4092).1) ||
    ((listMask 12844).2 && (listMask 4092).2))) = false
  rw [mask_12844, mask_4092] <;> decide

theorem avoid_16046_4092 : listAvoidPair (16046,4092) = true := by
  change (!(((listMask 16046).1 && (listMask 4092).1) ||
    ((listMask 16046).2 && (listMask 4092).2))) = true
  rw [mask_16046, mask_4092] <;> decide

theorem avoid_2385_5408 : listAvoidPair (2385,5408) = true := by
  change (!(((listMask 2385).1 && (listMask 5408).1) ||
    ((listMask 2385).2 && (listMask 5408).2))) = true
  rw [mask_2385, mask_5408] <;> decide

theorem avoid_6494_5408 : listAvoidPair (6494,5408) = false := by
  change (!(((listMask 6494).1 && (listMask 5408).1) ||
    ((listMask 6494).2 && (listMask 5408).2))) = false
  rw [mask_6494, mask_5408] <;> decide

theorem avoid_10219_5408 : listAvoidPair (10219,5408) = true := by
  change (!(((listMask 10219).1 && (listMask 5408).1) ||
    ((listMask 10219).2 && (listMask 5408).2))) = true
  rw [mask_10219, mask_5408] <;> decide

theorem avoid_12864_5408 : listAvoidPair (12864,5408) = true := by
  change (!(((listMask 12864).1 && (listMask 5408).1) ||
    ((listMask 12864).2 && (listMask 5408).2))) = true
  rw [mask_12864, mask_5408] <;> decide

theorem avoid_13358_5408 : listAvoidPair (13358,5408) = true := by
  change (!(((listMask 13358).1 && (listMask 5408).1) ||
    ((listMask 13358).2 && (listMask 5408).2))) = true
  rw [mask_13358, mask_5408] <;> decide

theorem avoid_13425_5408 : listAvoidPair (13425,5408) = true := by
  change (!(((listMask 13425).1 && (listMask 5408).1) ||
    ((listMask 13425).2 && (listMask 5408).2))) = true
  rw [mask_13425, mask_5408] <;> decide

theorem addChunk6AvoidFlags : addChunk6.map listAvoidPair = [false, true, true, false, true, true, true, true] := by
  simp only [addChunk6, List.map_cons, List.map_nil, avoid_12844_4092, avoid_16046_4092, avoid_2385_5408, avoid_6494_5408, avoid_10219_5408, avoid_12864_5408, avoid_13358_5408, avoid_13425_5408]

theorem addChunk6AvoidCard : (addChunk6.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk6AvoidFlags] <;> decide +kernel

theorem avoid_15643_5408 : listAvoidPair (15643,5408) = false := by
  change (!(((listMask 15643).1 && (listMask 5408).1) ||
    ((listMask 15643).2 && (listMask 5408).2))) = false
  rw [mask_15643, mask_5408] <;> decide

theorem avoid_16204_5408 : listAvoidPair (16204,5408) = true := by
  change (!(((listMask 16204).1 && (listMask 5408).1) ||
    ((listMask 16204).2 && (listMask 5408).2))) = true
  rw [mask_16204, mask_5408] <;> decide

theorem avoid_2385_6093 : listAvoidPair (2385,6093) = true := by
  change (!(((listMask 2385).1 && (listMask 6093).1) ||
    ((listMask 2385).2 && (listMask 6093).2))) = true
  rw [mask_2385, mask_6093] <;> decide

theorem avoid_4092_6093 : listAvoidPair (4092,6093) = false := by
  change (!(((listMask 4092).1 && (listMask 6093).1) ||
    ((listMask 4092).2 && (listMask 6093).2))) = false
  rw [mask_4092, mask_6093] <;> decide

theorem avoid_12277_6093 : listAvoidPair (12277,6093) = true := by
  change (!(((listMask 12277).1 && (listMask 6093).1) ||
    ((listMask 12277).2 && (listMask 6093).2))) = true
  rw [mask_12277, mask_6093] <;> decide

theorem avoid_13158_6093 : listAvoidPair (13158,6093) = true := by
  change (!(((listMask 13158).1 && (listMask 6093).1) ||
    ((listMask 13158).2 && (listMask 6093).2))) = true
  rw [mask_13158, mask_6093] <;> decide

theorem avoid_13364_6093 : listAvoidPair (13364,6093) = true := by
  change (!(((listMask 13364).1 && (listMask 6093).1) ||
    ((listMask 13364).2 && (listMask 6093).2))) = true
  rw [mask_13364, mask_6093] <;> decide

theorem avoid_13425_6093 : listAvoidPair (13425,6093) = true := by
  change (!(((listMask 13425).1 && (listMask 6093).1) ||
    ((listMask 13425).2 && (listMask 6093).2))) = true
  rw [mask_13425, mask_6093] <;> decide

theorem addChunk7AvoidFlags : addChunk7.map listAvoidPair = [false, true, true, false, true, true, true, true] := by
  simp only [addChunk7, List.map_cons, List.map_nil, avoid_15643_5408, avoid_16204_5408, avoid_2385_6093, avoid_4092_6093, avoid_12277_6093, avoid_13158_6093, avoid_13364_6093, avoid_13425_6093]

theorem addChunk7AvoidCard : (addChunk7.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk7AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
