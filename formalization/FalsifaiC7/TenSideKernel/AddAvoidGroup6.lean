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

theorem avoid_12844_13364 : listAvoidPair (12844,13364) = true := by
  change (!(((listMask 12844).1 && (listMask 13364).1) ||
    ((listMask 12844).2 && (listMask 13364).2))) = true
  rw [mask_12844, mask_13364] <;> decide

theorem avoid_16046_13364 : listAvoidPair (16046,13364) = false := by
  change (!(((listMask 16046).1 && (listMask 13364).1) ||
    ((listMask 16046).2 && (listMask 13364).2))) = false
  rw [mask_16046, mask_13364] <;> decide

theorem avoid_221_13425 : listAvoidPair (221,13425) = true := by
  change (!(((listMask 221).1 && (listMask 13425).1) ||
    ((listMask 221).2 && (listMask 13425).2))) = true
  rw [mask_221, mask_13425] <;> decide

theorem avoid_1825_13425 : listAvoidPair (1825,13425) = true := by
  change (!(((listMask 1825).1 && (listMask 13425).1) ||
    ((listMask 1825).2 && (listMask 13425).2))) = true
  rw [mask_1825, mask_13425] <;> decide

theorem avoid_3810_13425 : listAvoidPair (3810,13425) = true := by
  change (!(((listMask 3810).1 && (listMask 13425).1) ||
    ((listMask 3810).2 && (listMask 13425).2))) = true
  rw [mask_3810, mask_13425] <;> decide

theorem avoid_5408_13425 : listAvoidPair (5408,13425) = true := by
  change (!(((listMask 5408).1 && (listMask 13425).1) ||
    ((listMask 5408).2 && (listMask 13425).2))) = true
  rw [mask_5408, mask_13425] <;> decide

theorem avoid_6110_13425 : listAvoidPair (6110,13425) = false := by
  change (!(((listMask 6110).1 && (listMask 13425).1) ||
    ((listMask 6110).2 && (listMask 13425).2))) = false
  rw [mask_6110, mask_13425] <;> decide

theorem avoid_6846_13425 : listAvoidPair (6846,13425) = true := by
  change (!(((listMask 6846).1 && (listMask 13425).1) ||
    ((listMask 6846).2 && (listMask 13425).2))) = true
  rw [mask_6846, mask_13425] <;> decide

theorem addChunk24AvoidFlags : addChunk24.map listAvoidPair = [true, false, true, true, true, true, false, true] := by
  simp only [addChunk24, List.map_cons, List.map_nil, avoid_12844_13364, avoid_16046_13364, avoid_221_13425, avoid_1825_13425, avoid_3810_13425, avoid_5408_13425, avoid_6110_13425, avoid_6846_13425]

theorem addChunk24AvoidCard : (addChunk24.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk24AvoidFlags] <;> decide +kernel

theorem avoid_7525_13425 : listAvoidPair (7525,13425) = false := by
  change (!(((listMask 7525).1 && (listMask 13425).1) ||
    ((listMask 7525).2 && (listMask 13425).2))) = false
  rw [mask_7525, mask_13425] <;> decide

theorem avoid_9681_13425 : listAvoidPair (9681,13425) = true := by
  change (!(((listMask 9681).1 && (listMask 13425).1) ||
    ((listMask 9681).2 && (listMask 13425).2))) = true
  rw [mask_9681, mask_13425] <;> decide

theorem avoid_10429_13425 : listAvoidPair (10429,13425) = true := by
  change (!(((listMask 10429).1 && (listMask 13425).1) ||
    ((listMask 10429).2 && (listMask 13425).2))) = true
  rw [mask_10429, mask_13425] <;> decide

theorem avoid_10845_13425 : listAvoidPair (10845,13425) = true := by
  change (!(((listMask 10845).1 && (listMask 13425).1) ||
    ((listMask 10845).2 && (listMask 13425).2))) = true
  rw [mask_10845, mask_13425] <;> decide

theorem avoid_12844_13425 : listAvoidPair (12844,13425) = true := by
  change (!(((listMask 12844).1 && (listMask 13425).1) ||
    ((listMask 12844).2 && (listMask 13425).2))) = true
  rw [mask_12844, mask_13425] <;> decide

theorem avoid_12888_13425 : listAvoidPair (12888,13425) = true := by
  change (!(((listMask 12888).1 && (listMask 13425).1) ||
    ((listMask 12888).2 && (listMask 13425).2))) = true
  rw [mask_12888, mask_13425] <;> decide

theorem avoid_16046_13425 : listAvoidPair (16046,13425) = false := by
  change (!(((listMask 16046).1 && (listMask 13425).1) ||
    ((listMask 16046).2 && (listMask 13425).2))) = false
  rw [mask_16046, mask_13425] <;> decide

theorem avoid_16125_13425 : listAvoidPair (16125,13425) = true := by
  change (!(((listMask 16125).1 && (listMask 13425).1) ||
    ((listMask 16125).2 && (listMask 13425).2))) = true
  rw [mask_16125, mask_13425] <;> decide

theorem addChunk25AvoidFlags : addChunk25.map listAvoidPair = [false, true, true, true, true, true, false, true] := by
  simp only [addChunk25, List.map_cons, List.map_nil, avoid_7525_13425, avoid_9681_13425, avoid_10429_13425, avoid_10845_13425, avoid_12844_13425, avoid_12888_13425, avoid_16046_13425, avoid_16125_13425]

theorem addChunk25AvoidCard : (addChunk25.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk25AvoidFlags] <;> decide +kernel

theorem avoid_2182_13677 : listAvoidPair (2182,13677) = false := by
  change (!(((listMask 2182).1 && (listMask 13677).1) ||
    ((listMask 2182).2 && (listMask 13677).2))) = false
  rw [mask_2182, mask_13677] <;> decide

theorem avoid_6093_13677 : listAvoidPair (6093,13677) = true := by
  change (!(((listMask 6093).1 && (listMask 13677).1) ||
    ((listMask 6093).2 && (listMask 13677).2))) = true
  rw [mask_6093, mask_13677] <;> decide

theorem avoid_15822_13677 : listAvoidPair (15822,13677) = false := by
  change (!(((listMask 15822).1 && (listMask 13677).1) ||
    ((listMask 15822).2 && (listMask 13677).2))) = false
  rw [mask_15822, mask_13677] <;> decide

theorem avoid_2182_14733 : listAvoidPair (2182,14733) = false := by
  change (!(((listMask 2182).1 && (listMask 14733).1) ||
    ((listMask 2182).2 && (listMask 14733).2))) = false
  rw [mask_2182, mask_14733] <;> decide

theorem avoid_6093_14733 : listAvoidPair (6093,14733) = true := by
  change (!(((listMask 6093).1 && (listMask 14733).1) ||
    ((listMask 6093).2 && (listMask 14733).2))) = true
  rw [mask_6093, mask_14733] <;> decide

theorem avoid_15822_14733 : listAvoidPair (15822,14733) = false := by
  change (!(((listMask 15822).1 && (listMask 14733).1) ||
    ((listMask 15822).2 && (listMask 14733).2))) = false
  rw [mask_15822, mask_14733] <;> decide

theorem avoid_221_15643 : listAvoidPair (221,15643) = false := by
  change (!(((listMask 221).1 && (listMask 15643).1) ||
    ((listMask 221).2 && (listMask 15643).2))) = false
  rw [mask_221, mask_15643] <;> decide

theorem avoid_1825_15643 : listAvoidPair (1825,15643) = false := by
  change (!(((listMask 1825).1 && (listMask 15643).1) ||
    ((listMask 1825).2 && (listMask 15643).2))) = false
  rw [mask_1825, mask_15643] <;> decide

theorem addChunk26AvoidFlags : addChunk26.map listAvoidPair = [false, true, false, false, true, false, false, false] := by
  simp only [addChunk26, List.map_cons, List.map_nil, avoid_2182_13677, avoid_6093_13677, avoid_15822_13677, avoid_2182_14733, avoid_6093_14733, avoid_15822_14733, avoid_221_15643, avoid_1825_15643]

theorem addChunk26AvoidCard : (addChunk26.filter listAvoidPair).length = 2 := by
  rw [exchangeCountFlags, addChunk26AvoidFlags] <;> decide +kernel

theorem avoid_2182_15643 : listAvoidPair (2182,15643) = false := by
  change (!(((listMask 2182).1 && (listMask 15643).1) ||
    ((listMask 2182).2 && (listMask 15643).2))) = false
  rw [mask_2182, mask_15643] <;> decide

theorem avoid_3810_15643 : listAvoidPair (3810,15643) = false := by
  change (!(((listMask 3810).1 && (listMask 15643).1) ||
    ((listMask 3810).2 && (listMask 15643).2))) = false
  rw [mask_3810, mask_15643] <;> decide

theorem avoid_5408_15643 : listAvoidPair (5408,15643) = false := by
  change (!(((listMask 5408).1 && (listMask 15643).1) ||
    ((listMask 5408).2 && (listMask 15643).2))) = false
  rw [mask_5408, mask_15643] <;> decide

theorem avoid_6093_15643 : listAvoidPair (6093,15643) = false := by
  change (!(((listMask 6093).1 && (listMask 15643).1) ||
    ((listMask 6093).2 && (listMask 15643).2))) = false
  rw [mask_6093, mask_15643] <;> decide

theorem avoid_6846_15643 : listAvoidPair (6846,15643) = false := by
  change (!(((listMask 6846).1 && (listMask 15643).1) ||
    ((listMask 6846).2 && (listMask 15643).2))) = false
  rw [mask_6846, mask_15643] <;> decide

theorem avoid_10845_15643 : listAvoidPair (10845,15643) = false := by
  change (!(((listMask 10845).1 && (listMask 15643).1) ||
    ((listMask 10845).2 && (listMask 15643).2))) = false
  rw [mask_10845, mask_15643] <;> decide

theorem avoid_12888_15643 : listAvoidPair (12888,15643) = false := by
  change (!(((listMask 12888).1 && (listMask 15643).1) ||
    ((listMask 12888).2 && (listMask 15643).2))) = false
  rw [mask_12888, mask_15643] <;> decide

theorem avoid_15822_15643 : listAvoidPair (15822,15643) = false := by
  change (!(((listMask 15822).1 && (listMask 15643).1) ||
    ((listMask 15822).2 && (listMask 15643).2))) = false
  rw [mask_15822, mask_15643] <;> decide

theorem addChunk27AvoidFlags : addChunk27.map listAvoidPair = [false, false, false, false, false, false, false, false] := by
  simp only [addChunk27, List.map_cons, List.map_nil, avoid_2182_15643, avoid_3810_15643, avoid_5408_15643, avoid_6093_15643, avoid_6846_15643, avoid_10845_15643, avoid_12888_15643, avoid_15822_15643]

theorem addChunk27AvoidCard : (addChunk27.filter listAvoidPair).length = 0 := by
  rw [exchangeCountFlags, addChunk27AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
