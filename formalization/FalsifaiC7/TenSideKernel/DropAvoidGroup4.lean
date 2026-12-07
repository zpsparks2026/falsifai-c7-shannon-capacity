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

theorem avoid_8444_16204 : listAvoidPair (8444,16204) = true := by
  change (!(((listMask 8444).1 && (listMask 16204).1) ||
    ((listMask 8444).2 && (listMask 16204).2))) = true
  rw [mask_8444, mask_16204] <;> decide

theorem avoid_9632_16204 : listAvoidPair (9632,16204) = true := by
  change (!(((listMask 9632).1 && (listMask 16204).1) ||
    ((listMask 9632).2 && (listMask 16204).2))) = true
  rw [mask_9632, mask_16204] <;> decide

theorem avoid_10079_16204 : listAvoidPair (10079,16204) = false := by
  change (!(((listMask 10079).1 && (listMask 16204).1) ||
    ((listMask 10079).2 && (listMask 16204).2))) = false
  rw [mask_10079, mask_16204] <;> decide

theorem avoid_10436_16204 : listAvoidPair (10436,16204) = true := by
  change (!(((listMask 10436).1 && (listMask 16204).1) ||
    ((listMask 10436).2 && (listMask 16204).2))) = true
  rw [mask_10436, mask_16204] <;> decide

theorem avoid_12887_16204 : listAvoidPair (12887,16204) = true := by
  change (!(((listMask 12887).1 && (listMask 16204).1) ||
    ((listMask 12887).2 && (listMask 16204).2))) = true
  rw [mask_12887, mask_16204] <;> decide

theorem avoid_13239_16204 : listAvoidPair (13239,16204) = false := by
  change (!(((listMask 13239).1 && (listMask 16204).1) ||
    ((listMask 13239).2 && (listMask 16204).2))) = false
  rw [mask_13239, mask_16204] <;> decide

theorem avoid_16124_16204 : listAvoidPair (16124,16204) = true := by
  change (!(((listMask 16124).1 && (listMask 16204).1) ||
    ((listMask 16124).2 && (listMask 16204).2))) = true
  rw [mask_16124, mask_16204] <;> decide

theorem avoid_16388_16204 : listAvoidPair (16388,16204) = false := by
  change (!(((listMask 16388).1 && (listMask 16204).1) ||
    ((listMask 16388).2 && (listMask 16204).2))) = false
  rw [mask_16388, mask_16204] <;> decide

theorem avoid_2385_16388 : listAvoidPair (2385,16388) = false := by
  change (!(((listMask 2385).1 && (listMask 16388).1) ||
    ((listMask 2385).2 && (listMask 16388).2))) = false
  rw [mask_2385, mask_16388] <;> decide

theorem avoid_6494_16388 : listAvoidPair (6494,16388) = false := by
  change (!(((listMask 6494).1 && (listMask 16388).1) ||
    ((listMask 6494).2 && (listMask 16388).2))) = false
  rw [mask_6494, mask_16388] <;> decide

theorem avoid_10219_16388 : listAvoidPair (10219,16388) = false := by
  change (!(((listMask 10219).1 && (listMask 16388).1) ||
    ((listMask 10219).2 && (listMask 16388).2))) = false
  rw [mask_10219, mask_16388] <;> decide

theorem avoid_12864_16388 : listAvoidPair (12864,16388) = false := by
  change (!(((listMask 12864).1 && (listMask 16388).1) ||
    ((listMask 12864).2 && (listMask 16388).2))) = false
  rw [mask_12864, mask_16388] <;> decide

theorem avoid_13358_16388 : listAvoidPair (13358,16388) = false := by
  change (!(((listMask 13358).1 && (listMask 16388).1) ||
    ((listMask 13358).2 && (listMask 16388).2))) = false
  rw [mask_13358, mask_16388] <;> decide

theorem avoid_13425_16388 : listAvoidPair (13425,16388) = false := by
  change (!(((listMask 13425).1 && (listMask 16388).1) ||
    ((listMask 13425).2 && (listMask 16388).2))) = false
  rw [mask_13425, mask_16388] <;> decide

theorem avoid_15643_16388 : listAvoidPair (15643,16388) = false := by
  change (!(((listMask 15643).1 && (listMask 16388).1) ||
    ((listMask 15643).2 && (listMask 16388).2))) = false
  rw [mask_15643, mask_16388] <;> decide

theorem avoid_16204_16388 : listAvoidPair (16204,16388) = false := by
  change (!(((listMask 16204).1 && (listMask 16388).1) ||
    ((listMask 16204).2 && (listMask 16388).2))) = false
  rw [mask_16204, mask_16388] <;> decide

theorem dropChunk16AvoidFlags : dropChunk16.map listAvoidPair = [true, true, false, true, true, false, true, false, false, false, false, false, false, false, false, false] := by
  simp only [dropChunk16, List.map_cons, List.map_nil, avoid_8444_16204, avoid_9632_16204, avoid_10079_16204, avoid_10436_16204, avoid_12887_16204, avoid_13239_16204, avoid_16124_16204, avoid_16388_16204, avoid_2385_16388, avoid_6494_16388, avoid_10219_16388, avoid_12864_16388, avoid_13358_16388, avoid_13425_16388, avoid_15643_16388, avoid_16204_16388]

theorem dropChunk16AvoidCard : (dropChunk16.filter listAvoidPair).length = 5 := by
  rw [exchangeCountFlags, dropChunk16AvoidFlags] <;> decide +kernel


end FalsifaiC7.TenSide
