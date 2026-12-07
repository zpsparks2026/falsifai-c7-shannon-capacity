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

theorem avoid_2385_221 : listAvoidPair (2385,221) = true := by
  change (!(((listMask 2385).1 && (listMask 221).1) ||
    ((listMask 2385).2 && (listMask 221).2))) = true
  rw [mask_2385, mask_221] <;> decide

theorem avoid_6494_221 : listAvoidPair (6494,221) = false := by
  change (!(((listMask 6494).1 && (listMask 221).1) ||
    ((listMask 6494).2 && (listMask 221).2))) = false
  rw [mask_6494, mask_221] <;> decide

theorem avoid_10219_221 : listAvoidPair (10219,221) = true := by
  change (!(((listMask 10219).1 && (listMask 221).1) ||
    ((listMask 10219).2 && (listMask 221).2))) = true
  rw [mask_10219, mask_221] <;> decide

theorem avoid_12864_221 : listAvoidPair (12864,221) = true := by
  change (!(((listMask 12864).1 && (listMask 221).1) ||
    ((listMask 12864).2 && (listMask 221).2))) = true
  rw [mask_12864, mask_221] <;> decide

theorem avoid_13364_221 : listAvoidPair (13364,221) = true := by
  change (!(((listMask 13364).1 && (listMask 221).1) ||
    ((listMask 13364).2 && (listMask 221).2))) = true
  rw [mask_13364, mask_221] <;> decide

theorem avoid_13425_221 : listAvoidPair (13425,221) = true := by
  change (!(((listMask 13425).1 && (listMask 221).1) ||
    ((listMask 13425).2 && (listMask 221).2))) = true
  rw [mask_13425, mask_221] <;> decide

theorem avoid_15685_221 : listAvoidPair (15685,221) = false := by
  change (!(((listMask 15685).1 && (listMask 221).1) ||
    ((listMask 15685).2 && (listMask 221).2))) = false
  rw [mask_15685, mask_221] <;> decide

theorem avoid_16204_221 : listAvoidPair (16204,221) = true := by
  change (!(((listMask 16204).1 && (listMask 221).1) ||
    ((listMask 16204).2 && (listMask 221).2))) = true
  rw [mask_16204, mask_221] <;> decide

theorem addChunk0AvoidFlags : addChunk0.map listAvoidPair = [true, false, true, true, true, true, false, true] := by
  simp only [addChunk0, List.map_cons, List.map_nil, avoid_2385_221, avoid_6494_221, avoid_10219_221, avoid_12864_221, avoid_13364_221, avoid_13425_221, avoid_15685_221, avoid_16204_221]

theorem addChunk0AvoidCard : (addChunk0.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk0AvoidFlags] <;> decide +kernel

theorem avoid_2385_1825 : listAvoidPair (2385,1825) = true := by
  change (!(((listMask 2385).1 && (listMask 1825).1) ||
    ((listMask 2385).2 && (listMask 1825).2))) = true
  rw [mask_2385, mask_1825] <;> decide

theorem avoid_6494_1825 : listAvoidPair (6494,1825) = false := by
  change (!(((listMask 6494).1 && (listMask 1825).1) ||
    ((listMask 6494).2 && (listMask 1825).2))) = false
  rw [mask_6494, mask_1825] <;> decide

theorem avoid_10219_1825 : listAvoidPair (10219,1825) = true := by
  change (!(((listMask 10219).1 && (listMask 1825).1) ||
    ((listMask 10219).2 && (listMask 1825).2))) = true
  rw [mask_10219, mask_1825] <;> decide

theorem avoid_12864_1825 : listAvoidPair (12864,1825) = true := by
  change (!(((listMask 12864).1 && (listMask 1825).1) ||
    ((listMask 12864).2 && (listMask 1825).2))) = true
  rw [mask_12864, mask_1825] <;> decide

theorem avoid_13358_1825 : listAvoidPair (13358,1825) = true := by
  change (!(((listMask 13358).1 && (listMask 1825).1) ||
    ((listMask 13358).2 && (listMask 1825).2))) = true
  rw [mask_13358, mask_1825] <;> decide

theorem avoid_13425_1825 : listAvoidPair (13425,1825) = true := by
  change (!(((listMask 13425).1 && (listMask 1825).1) ||
    ((listMask 13425).2 && (listMask 1825).2))) = true
  rw [mask_13425, mask_1825] <;> decide

theorem avoid_15685_1825 : listAvoidPair (15685,1825) = false := by
  change (!(((listMask 15685).1 && (listMask 1825).1) ||
    ((listMask 15685).2 && (listMask 1825).2))) = false
  rw [mask_15685, mask_1825] <;> decide

theorem avoid_16204_1825 : listAvoidPair (16204,1825) = true := by
  change (!(((listMask 16204).1 && (listMask 1825).1) ||
    ((listMask 16204).2 && (listMask 1825).2))) = true
  rw [mask_16204, mask_1825] <;> decide

theorem addChunk1AvoidFlags : addChunk1.map listAvoidPair = [true, false, true, true, true, true, false, true] := by
  simp only [addChunk1, List.map_cons, List.map_nil, avoid_2385_1825, avoid_6494_1825, avoid_10219_1825, avoid_12864_1825, avoid_13358_1825, avoid_13425_1825, avoid_15685_1825, avoid_16204_1825]

theorem addChunk1AvoidCard : (addChunk1.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk1AvoidFlags] <;> decide +kernel

theorem avoid_2385_2182 : listAvoidPair (2385,2182) = false := by
  change (!(((listMask 2385).1 && (listMask 2182).1) ||
    ((listMask 2385).2 && (listMask 2182).2))) = false
  rw [mask_2385, mask_2182] <;> decide

theorem avoid_4092_2182 : listAvoidPair (4092,2182) = false := by
  change (!(((listMask 4092).1 && (listMask 2182).1) ||
    ((listMask 4092).2 && (listMask 2182).2))) = false
  rw [mask_4092, mask_2182] <;> decide

theorem avoid_12277_2182 : listAvoidPair (12277,2182) = false := by
  change (!(((listMask 12277).1 && (listMask 2182).1) ||
    ((listMask 12277).2 && (listMask 2182).2))) = false
  rw [mask_12277, mask_2182] <;> decide

theorem avoid_13158_2182 : listAvoidPair (13158,2182) = false := by
  change (!(((listMask 13158).1 && (listMask 2182).1) ||
    ((listMask 13158).2 && (listMask 2182).2))) = false
  rw [mask_13158, mask_2182] <;> decide

theorem avoid_13364_2182 : listAvoidPair (13364,2182) = false := by
  change (!(((listMask 13364).1 && (listMask 2182).1) ||
    ((listMask 13364).2 && (listMask 2182).2))) = false
  rw [mask_13364, mask_2182] <;> decide

theorem avoid_13425_2182 : listAvoidPair (13425,2182) = false := by
  change (!(((listMask 13425).1 && (listMask 2182).1) ||
    ((listMask 13425).2 && (listMask 2182).2))) = false
  rw [mask_13425, mask_2182] <;> decide

theorem avoid_15685_2182 : listAvoidPair (15685,2182) = false := by
  change (!(((listMask 15685).1 && (listMask 2182).1) ||
    ((listMask 15685).2 && (listMask 2182).2))) = false
  rw [mask_15685, mask_2182] <;> decide

theorem avoid_16204_2182 : listAvoidPair (16204,2182) = false := by
  change (!(((listMask 16204).1 && (listMask 2182).1) ||
    ((listMask 16204).2 && (listMask 2182).2))) = false
  rw [mask_16204, mask_2182] <;> decide

theorem addChunk2AvoidFlags : addChunk2.map listAvoidPair = [false, false, false, false, false, false, false, false] := by
  simp only [addChunk2, List.map_cons, List.map_nil, avoid_2385_2182, avoid_4092_2182, avoid_12277_2182, avoid_13158_2182, avoid_13364_2182, avoid_13425_2182, avoid_15685_2182, avoid_16204_2182]

theorem addChunk2AvoidCard : (addChunk2.filter listAvoidPair).length = 0 := by
  rw [exchangeCountFlags, addChunk2AvoidFlags] <;> decide +kernel

theorem avoid_221_2385 : listAvoidPair (221,2385) = true := by
  change (!(((listMask 221).1 && (listMask 2385).1) ||
    ((listMask 221).2 && (listMask 2385).2))) = true
  rw [mask_221, mask_2385] <;> decide

theorem avoid_1825_2385 : listAvoidPair (1825,2385) = true := by
  change (!(((listMask 1825).1 && (listMask 2385).1) ||
    ((listMask 1825).2 && (listMask 2385).2))) = true
  rw [mask_1825, mask_2385] <;> decide

theorem avoid_3810_2385 : listAvoidPair (3810,2385) = true := by
  change (!(((listMask 3810).1 && (listMask 2385).1) ||
    ((listMask 3810).2 && (listMask 2385).2))) = true
  rw [mask_3810, mask_2385] <;> decide

theorem avoid_5408_2385 : listAvoidPair (5408,2385) = true := by
  change (!(((listMask 5408).1 && (listMask 2385).1) ||
    ((listMask 5408).2 && (listMask 2385).2))) = true
  rw [mask_5408, mask_2385] <;> decide

theorem avoid_6110_2385 : listAvoidPair (6110,2385) = false := by
  change (!(((listMask 6110).1 && (listMask 2385).1) ||
    ((listMask 6110).2 && (listMask 2385).2))) = false
  rw [mask_6110, mask_2385] <;> decide

theorem avoid_6846_2385 : listAvoidPair (6846,2385) = true := by
  change (!(((listMask 6846).1 && (listMask 2385).1) ||
    ((listMask 6846).2 && (listMask 2385).2))) = true
  rw [mask_6846, mask_2385] <;> decide

theorem avoid_7525_2385 : listAvoidPair (7525,2385) = false := by
  change (!(((listMask 7525).1 && (listMask 2385).1) ||
    ((listMask 7525).2 && (listMask 2385).2))) = false
  rw [mask_7525, mask_2385] <;> decide

theorem avoid_9681_2385 : listAvoidPair (9681,2385) = true := by
  change (!(((listMask 9681).1 && (listMask 2385).1) ||
    ((listMask 9681).2 && (listMask 2385).2))) = true
  rw [mask_9681, mask_2385] <;> decide

theorem addChunk3AvoidFlags : addChunk3.map listAvoidPair = [true, true, true, true, false, true, false, true] := by
  simp only [addChunk3, List.map_cons, List.map_nil, avoid_221_2385, avoid_1825_2385, avoid_3810_2385, avoid_5408_2385, avoid_6110_2385, avoid_6846_2385, avoid_7525_2385, avoid_9681_2385]

theorem addChunk3AvoidCard : (addChunk3.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk3AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
