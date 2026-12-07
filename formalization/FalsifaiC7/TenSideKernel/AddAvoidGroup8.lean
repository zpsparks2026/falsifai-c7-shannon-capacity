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

theorem avoid_15685_16125 : listAvoidPair (15685,16125) = false := by
  change (!(((listMask 15685).1 && (listMask 16125).1) ||
    ((listMask 15685).2 && (listMask 16125).2))) = false
  rw [mask_15685, mask_16125] <;> decide

theorem avoid_16204_16125 : listAvoidPair (16204,16125) = true := by
  change (!(((listMask 16204).1 && (listMask 16125).1) ||
    ((listMask 16204).2 && (listMask 16125).2))) = true
  rw [mask_16204, mask_16125] <;> decide

theorem avoid_221_16204 : listAvoidPair (221,16204) = true := by
  change (!(((listMask 221).1 && (listMask 16204).1) ||
    ((listMask 221).2 && (listMask 16204).2))) = true
  rw [mask_221, mask_16204] <;> decide

theorem avoid_1825_16204 : listAvoidPair (1825,16204) = true := by
  change (!(((listMask 1825).1 && (listMask 16204).1) ||
    ((listMask 1825).2 && (listMask 16204).2))) = true
  rw [mask_1825, mask_16204] <;> decide

theorem avoid_3810_16204 : listAvoidPair (3810,16204) = true := by
  change (!(((listMask 3810).1 && (listMask 16204).1) ||
    ((listMask 3810).2 && (listMask 16204).2))) = true
  rw [mask_3810, mask_16204] <;> decide

theorem avoid_5408_16204 : listAvoidPair (5408,16204) = true := by
  change (!(((listMask 5408).1 && (listMask 16204).1) ||
    ((listMask 5408).2 && (listMask 16204).2))) = true
  rw [mask_5408, mask_16204] <;> decide

theorem avoid_6110_16204 : listAvoidPair (6110,16204) = false := by
  change (!(((listMask 6110).1 && (listMask 16204).1) ||
    ((listMask 6110).2 && (listMask 16204).2))) = false
  rw [mask_6110, mask_16204] <;> decide

theorem avoid_6846_16204 : listAvoidPair (6846,16204) = true := by
  change (!(((listMask 6846).1 && (listMask 16204).1) ||
    ((listMask 6846).2 && (listMask 16204).2))) = true
  rw [mask_6846, mask_16204] <;> decide

theorem addChunk32AvoidFlags : addChunk32.map listAvoidPair = [false, true, true, true, true, true, false, true] := by
  simp only [addChunk32, List.map_cons, List.map_nil, avoid_15685_16125, avoid_16204_16125, avoid_221_16204, avoid_1825_16204, avoid_3810_16204, avoid_5408_16204, avoid_6110_16204, avoid_6846_16204]

theorem addChunk32AvoidCard : (addChunk32.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk32AvoidFlags] <;> decide +kernel

theorem avoid_7525_16204 : listAvoidPair (7525,16204) = false := by
  change (!(((listMask 7525).1 && (listMask 16204).1) ||
    ((listMask 7525).2 && (listMask 16204).2))) = false
  rw [mask_7525, mask_16204] <;> decide

theorem avoid_9681_16204 : listAvoidPair (9681,16204) = true := by
  change (!(((listMask 9681).1 && (listMask 16204).1) ||
    ((listMask 9681).2 && (listMask 16204).2))) = true
  rw [mask_9681, mask_16204] <;> decide

theorem avoid_10429_16204 : listAvoidPair (10429,16204) = true := by
  change (!(((listMask 10429).1 && (listMask 16204).1) ||
    ((listMask 10429).2 && (listMask 16204).2))) = true
  rw [mask_10429, mask_16204] <;> decide

theorem avoid_10845_16204 : listAvoidPair (10845,16204) = true := by
  change (!(((listMask 10845).1 && (listMask 16204).1) ||
    ((listMask 10845).2 && (listMask 16204).2))) = true
  rw [mask_10845, mask_16204] <;> decide

theorem avoid_12844_16204 : listAvoidPair (12844,16204) = true := by
  change (!(((listMask 12844).1 && (listMask 16204).1) ||
    ((listMask 12844).2 && (listMask 16204).2))) = true
  rw [mask_12844, mask_16204] <;> decide

theorem avoid_12888_16204 : listAvoidPair (12888,16204) = true := by
  change (!(((listMask 12888).1 && (listMask 16204).1) ||
    ((listMask 12888).2 && (listMask 16204).2))) = true
  rw [mask_12888, mask_16204] <;> decide

theorem avoid_16046_16204 : listAvoidPair (16046,16204) = false := by
  change (!(((listMask 16046).1 && (listMask 16204).1) ||
    ((listMask 16046).2 && (listMask 16204).2))) = false
  rw [mask_16046, mask_16204] <;> decide

theorem avoid_16125_16204 : listAvoidPair (16125,16204) = true := by
  change (!(((listMask 16125).1 && (listMask 16204).1) ||
    ((listMask 16125).2 && (listMask 16204).2))) = true
  rw [mask_16125, mask_16204] <;> decide

theorem addChunk33AvoidFlags : addChunk33.map listAvoidPair = [false, true, true, true, true, true, false, true] := by
  simp only [addChunk33, List.map_cons, List.map_nil, avoid_7525_16204, avoid_9681_16204, avoid_10429_16204, avoid_10845_16204, avoid_12844_16204, avoid_12888_16204, avoid_16046_16204, avoid_16125_16204]

theorem addChunk33AvoidCard : (addChunk33.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk33AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
