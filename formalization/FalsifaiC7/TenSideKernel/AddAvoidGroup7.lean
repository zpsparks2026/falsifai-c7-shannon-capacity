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

theorem avoid_16125_15643 : listAvoidPair (16125,15643) = false := by
  change (!(((listMask 16125).1 && (listMask 15643).1) ||
    ((listMask 16125).2 && (listMask 15643).2))) = false
  rw [mask_16125, mask_15643] <;> decide

theorem avoid_6110_15685 : listAvoidPair (6110,15685) = true := by
  change (!(((listMask 6110).1 && (listMask 15685).1) ||
    ((listMask 6110).2 && (listMask 15685).2))) = true
  rw [mask_6110, mask_15685] <;> decide

theorem avoid_7525_15685 : listAvoidPair (7525,15685) = false := by
  change (!(((listMask 7525).1 && (listMask 15685).1) ||
    ((listMask 7525).2 && (listMask 15685).2))) = false
  rw [mask_7525, mask_15685] <;> decide

theorem avoid_9681_15685 : listAvoidPair (9681,15685) = false := by
  change (!(((listMask 9681).1 && (listMask 15685).1) ||
    ((listMask 9681).2 && (listMask 15685).2))) = false
  rw [mask_9681, mask_15685] <;> decide

theorem avoid_10429_15685 : listAvoidPair (10429,15685) = false := by
  change (!(((listMask 10429).1 && (listMask 15685).1) ||
    ((listMask 10429).2 && (listMask 15685).2))) = false
  rw [mask_10429, mask_15685] <;> decide

theorem avoid_12844_15685 : listAvoidPair (12844,15685) = false := by
  change (!(((listMask 12844).1 && (listMask 15685).1) ||
    ((listMask 12844).2 && (listMask 15685).2))) = false
  rw [mask_12844, mask_15685] <;> decide

theorem avoid_16046_15685 : listAvoidPair (16046,15685) = true := by
  change (!(((listMask 16046).1 && (listMask 15685).1) ||
    ((listMask 16046).2 && (listMask 15685).2))) = true
  rw [mask_16046, mask_15685] <;> decide

theorem avoid_2385_15822 : listAvoidPair (2385,15822) = false := by
  change (!(((listMask 2385).1 && (listMask 15822).1) ||
    ((listMask 2385).2 && (listMask 15822).2))) = false
  rw [mask_2385, mask_15822] <;> decide

theorem addChunk28AvoidFlags : addChunk28.map listAvoidPair = [false, true, false, false, false, false, true, false] := by
  simp only [addChunk28, List.map_cons, List.map_nil, avoid_16125_15643, avoid_6110_15685, avoid_7525_15685, avoid_9681_15685, avoid_10429_15685, avoid_12844_15685, avoid_16046_15685, avoid_2385_15822]

theorem addChunk28AvoidCard : (addChunk28.filter listAvoidPair).length = 2 := by
  rw [exchangeCountFlags, addChunk28AvoidFlags] <;> decide +kernel

theorem avoid_4092_15822 : listAvoidPair (4092,15822) = false := by
  change (!(((listMask 4092).1 && (listMask 15822).1) ||
    ((listMask 4092).2 && (listMask 15822).2))) = false
  rw [mask_4092, mask_15822] <;> decide

theorem avoid_12277_15822 : listAvoidPair (12277,15822) = false := by
  change (!(((listMask 12277).1 && (listMask 15822).1) ||
    ((listMask 12277).2 && (listMask 15822).2))) = false
  rw [mask_12277, mask_15822] <;> decide

theorem avoid_13158_15822 : listAvoidPair (13158,15822) = false := by
  change (!(((listMask 13158).1 && (listMask 15822).1) ||
    ((listMask 13158).2 && (listMask 15822).2))) = false
  rw [mask_13158, mask_15822] <;> decide

theorem avoid_13364_15822 : listAvoidPair (13364,15822) = false := by
  change (!(((listMask 13364).1 && (listMask 15822).1) ||
    ((listMask 13364).2 && (listMask 15822).2))) = false
  rw [mask_13364, mask_15822] <;> decide

theorem avoid_13425_15822 : listAvoidPair (13425,15822) = false := by
  change (!(((listMask 13425).1 && (listMask 15822).1) ||
    ((listMask 13425).2 && (listMask 15822).2))) = false
  rw [mask_13425, mask_15822] <;> decide

theorem avoid_15685_15822 : listAvoidPair (15685,15822) = false := by
  change (!(((listMask 15685).1 && (listMask 15822).1) ||
    ((listMask 15685).2 && (listMask 15822).2))) = false
  rw [mask_15685, mask_15822] <;> decide

theorem avoid_16204_15822 : listAvoidPair (16204,15822) = false := by
  change (!(((listMask 16204).1 && (listMask 15822).1) ||
    ((listMask 16204).2 && (listMask 15822).2))) = false
  rw [mask_16204, mask_15822] <;> decide

theorem avoid_2182_15910 : listAvoidPair (2182,15910) = false := by
  change (!(((listMask 2182).1 && (listMask 15910).1) ||
    ((listMask 2182).2 && (listMask 15910).2))) = false
  rw [mask_2182, mask_15910] <;> decide

theorem addChunk29AvoidFlags : addChunk29.map listAvoidPair = [false, false, false, false, false, false, false, false] := by
  simp only [addChunk29, List.map_cons, List.map_nil, avoid_4092_15822, avoid_12277_15822, avoid_13158_15822, avoid_13364_15822, avoid_13425_15822, avoid_15685_15822, avoid_16204_15822, avoid_2182_15910]

theorem addChunk29AvoidCard : (addChunk29.filter listAvoidPair).length = 0 := by
  rw [exchangeCountFlags, addChunk29AvoidFlags] <;> decide +kernel

theorem avoid_6093_15910 : listAvoidPair (6093,15910) = true := by
  change (!(((listMask 6093).1 && (listMask 15910).1) ||
    ((listMask 6093).2 && (listMask 15910).2))) = true
  rw [mask_6093, mask_15910] <;> decide

theorem avoid_15822_15910 : listAvoidPair (15822,15910) = false := by
  change (!(((listMask 15822).1 && (listMask 15910).1) ||
    ((listMask 15822).2 && (listMask 15910).2))) = false
  rw [mask_15822, mask_15910] <;> decide

theorem avoid_6494_16046 : listAvoidPair (6494,16046) = true := by
  change (!(((listMask 6494).1 && (listMask 16046).1) ||
    ((listMask 6494).2 && (listMask 16046).2))) = true
  rw [mask_6494, mask_16046] <;> decide

theorem avoid_10219_16046 : listAvoidPair (10219,16046) = false := by
  change (!(((listMask 10219).1 && (listMask 16046).1) ||
    ((listMask 10219).2 && (listMask 16046).2))) = false
  rw [mask_10219, mask_16046] <;> decide

theorem avoid_12864_16046 : listAvoidPair (12864,16046) = false := by
  change (!(((listMask 12864).1 && (listMask 16046).1) ||
    ((listMask 12864).2 && (listMask 16046).2))) = false
  rw [mask_12864, mask_16046] <;> decide

theorem avoid_13358_16046 : listAvoidPair (13358,16046) = false := by
  change (!(((listMask 13358).1 && (listMask 16046).1) ||
    ((listMask 13358).2 && (listMask 16046).2))) = false
  rw [mask_13358, mask_16046] <;> decide

theorem avoid_13677_16046 : listAvoidPair (13677,16046) = false := by
  change (!(((listMask 13677).1 && (listMask 16046).1) ||
    ((listMask 13677).2 && (listMask 16046).2))) = false
  rw [mask_13677, mask_16046] <;> decide

theorem avoid_14733_16046 : listAvoidPair (14733,16046) = false := by
  change (!(((listMask 14733).1 && (listMask 16046).1) ||
    ((listMask 14733).2 && (listMask 16046).2))) = false
  rw [mask_14733, mask_16046] <;> decide

theorem addChunk30AvoidFlags : addChunk30.map listAvoidPair = [true, false, true, false, false, false, false, false] := by
  simp only [addChunk30, List.map_cons, List.map_nil, avoid_6093_15910, avoid_15822_15910, avoid_6494_16046, avoid_10219_16046, avoid_12864_16046, avoid_13358_16046, avoid_13677_16046, avoid_14733_16046]

theorem addChunk30AvoidCard : (addChunk30.filter listAvoidPair).length = 2 := by
  rw [exchangeCountFlags, addChunk30AvoidFlags] <;> decide +kernel

theorem avoid_15643_16046 : listAvoidPair (15643,16046) = true := by
  change (!(((listMask 15643).1 && (listMask 16046).1) ||
    ((listMask 15643).2 && (listMask 16046).2))) = true
  rw [mask_15643, mask_16046] <;> decide

theorem avoid_15910_16046 : listAvoidPair (15910,16046) = false := by
  change (!(((listMask 15910).1 && (listMask 16046).1) ||
    ((listMask 15910).2 && (listMask 16046).2))) = false
  rw [mask_15910, mask_16046] <;> decide

theorem avoid_2385_16125 : listAvoidPair (2385,16125) = true := by
  change (!(((listMask 2385).1 && (listMask 16125).1) ||
    ((listMask 2385).2 && (listMask 16125).2))) = true
  rw [mask_2385, mask_16125] <;> decide

theorem avoid_6494_16125 : listAvoidPair (6494,16125) = false := by
  change (!(((listMask 6494).1 && (listMask 16125).1) ||
    ((listMask 6494).2 && (listMask 16125).2))) = false
  rw [mask_6494, mask_16125] <;> decide

theorem avoid_10219_16125 : listAvoidPair (10219,16125) = true := by
  change (!(((listMask 10219).1 && (listMask 16125).1) ||
    ((listMask 10219).2 && (listMask 16125).2))) = true
  rw [mask_10219, mask_16125] <;> decide

theorem avoid_12864_16125 : listAvoidPair (12864,16125) = true := by
  change (!(((listMask 12864).1 && (listMask 16125).1) ||
    ((listMask 12864).2 && (listMask 16125).2))) = true
  rw [mask_12864, mask_16125] <;> decide

theorem avoid_13364_16125 : listAvoidPair (13364,16125) = true := by
  change (!(((listMask 13364).1 && (listMask 16125).1) ||
    ((listMask 13364).2 && (listMask 16125).2))) = true
  rw [mask_13364, mask_16125] <;> decide

theorem avoid_13425_16125 : listAvoidPair (13425,16125) = true := by
  change (!(((listMask 13425).1 && (listMask 16125).1) ||
    ((listMask 13425).2 && (listMask 16125).2))) = true
  rw [mask_13425, mask_16125] <;> decide

theorem addChunk31AvoidFlags : addChunk31.map listAvoidPair = [true, false, true, false, true, true, true, true] := by
  simp only [addChunk31, List.map_cons, List.map_nil, avoid_15643_16046, avoid_15910_16046, avoid_2385_16125, avoid_6494_16125, avoid_10219_16125, avoid_12864_16125, avoid_13364_16125, avoid_13425_16125]

theorem addChunk31AvoidCard : (addChunk31.filter listAvoidPair).length = 6 := by
  rw [exchangeCountFlags, addChunk31AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
