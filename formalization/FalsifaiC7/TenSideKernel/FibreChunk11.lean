/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Candidate: uncompiled; exact original obligations retained. -/
import FalsifaiC7.TenSideFibreData

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

private theorem pointFibre176 : (List.finRange 7).all (fibreOK (16046,13158)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16046)).all (fun x =>
        ((tList 0).filter (wconf 13158)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16046, fibreFilter_0_13158] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16046)).all (fun x =>
        ((tList 3).filter (wconf 13158)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16046, fibreFilter_3_13158] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16046)).all (fun x =>
        ((tList 2).filter (wconf 13158)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16046, fibreFilter_2_13158] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16046)).all (fun x =>
        ((tList 6).filter (wconf 13158)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16046, fibreFilter_6_13158] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16046)).all (fun x =>
        ((tList 5).filter (wconf 13158)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16046, fibreFilter_5_13158] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16046)).all (fun x =>
        ((tList 1).filter (wconf 13158)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16046, fibreFilter_1_13158] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16046)).all (fun x =>
        ((tList 4).filter (wconf 13158)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16046, fibreFilter_4_13158] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre177 : (List.finRange 7).all (fibreOK (221,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 221)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_221, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 221)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_221, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 221)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_221, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 221)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_221, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 221)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_221, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 221)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_221, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 221)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_221, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre178 : (List.finRange 7).all (fibreOK (1825,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 1825)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_1825, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 1825)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_1825, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 1825)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_1825, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 1825)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_1825, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 1825)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_1825, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 1825)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_1825, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 1825)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_1825, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre179 : (List.finRange 7).all (fibreOK (2182,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2182)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2182, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2182)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2182, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2182)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2182, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2182)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2182, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2182)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2182, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2182)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2182, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2182)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2182, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre180 : (List.finRange 7).all (fibreOK (3810,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 3810)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_3810, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 3810)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_3810, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 3810)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_3810, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 3810)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_3810, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 3810)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_3810, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 3810)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_3810, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 3810)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_3810, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre181 : (List.finRange 7).all (fibreOK (5408,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 5408)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_5408, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 5408)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_5408, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 5408)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_5408, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 5408)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_5408, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 5408)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_5408, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 5408)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_5408, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 5408)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_5408, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre182 : (List.finRange 7).all (fibreOK (6093,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6093)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6093, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6093)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6093, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6093)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6093, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6093)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6093, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6093)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6093, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6093)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6093, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6093)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6093, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre183 : (List.finRange 7).all (fibreOK (6846,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6846)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6846, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6846)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6846, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6846)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6846, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6846)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6846, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6846)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6846, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6846)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6846, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6846)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6846, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK22 : addChunk22.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk22
  simp only [List.all_cons, List.all_nil, pointFibre176, pointFibre177, pointFibre178, pointFibre179, pointFibre180, pointFibre181, pointFibre182, pointFibre183] <;> rfl

private theorem pointFibre184 : (List.finRange 7).all (fibreOK (9681,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 9681)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_9681, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 9681)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_9681, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 9681)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_9681, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 9681)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_9681, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 9681)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_9681, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 9681)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_9681, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 9681)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_9681, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre185 : (List.finRange 7).all (fibreOK (10845,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10845)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10845, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10845)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10845, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10845)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10845, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10845)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10845, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10845)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10845, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10845)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10845, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10845)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10845, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre186 : (List.finRange 7).all (fibreOK (12888,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12888)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12888, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12888)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12888, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12888)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12888, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12888)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12888, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12888)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12888, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12888)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12888, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12888)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12888, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre187 : (List.finRange 7).all (fibreOK (15822,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15822)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15822, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15822)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15822, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15822)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15822, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15822)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15822, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15822)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15822, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15822)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15822, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15822)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15822, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre188 : (List.finRange 7).all (fibreOK (16125,13358)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16125)).all (fun x =>
        ((tList 0).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16125, fibreFilter_0_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16125)).all (fun x =>
        ((tList 3).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16125, fibreFilter_3_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16125)).all (fun x =>
        ((tList 2).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16125, fibreFilter_2_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16125)).all (fun x =>
        ((tList 6).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16125, fibreFilter_6_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16125)).all (fun x =>
        ((tList 5).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16125, fibreFilter_5_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16125)).all (fun x =>
        ((tList 1).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16125, fibreFilter_1_13358] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16125)).all (fun x =>
        ((tList 4).filter (wconf 13358)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16125, fibreFilter_4_13358] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre189 : (List.finRange 7).all (fibreOK (6110,13364)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6110)).all (fun x =>
        ((tList 0).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6110, fibreFilter_0_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6110)).all (fun x =>
        ((tList 3).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6110, fibreFilter_3_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6110)).all (fun x =>
        ((tList 2).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6110, fibreFilter_2_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6110)).all (fun x =>
        ((tList 6).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6110, fibreFilter_6_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6110)).all (fun x =>
        ((tList 5).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6110, fibreFilter_5_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6110)).all (fun x =>
        ((tList 1).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6110, fibreFilter_1_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6110)).all (fun x =>
        ((tList 4).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6110, fibreFilter_4_13364] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre190 : (List.finRange 7).all (fibreOK (7525,13364)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 7525)).all (fun x =>
        ((tList 0).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_7525, fibreFilter_0_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 7525)).all (fun x =>
        ((tList 3).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_7525, fibreFilter_3_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 7525)).all (fun x =>
        ((tList 2).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_7525, fibreFilter_2_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 7525)).all (fun x =>
        ((tList 6).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_7525, fibreFilter_6_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 7525)).all (fun x =>
        ((tList 5).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_7525, fibreFilter_5_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 7525)).all (fun x =>
        ((tList 1).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_7525, fibreFilter_1_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 7525)).all (fun x =>
        ((tList 4).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_7525, fibreFilter_4_13364] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre191 : (List.finRange 7).all (fibreOK (10429,13364)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10429)).all (fun x =>
        ((tList 0).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10429, fibreFilter_0_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10429)).all (fun x =>
        ((tList 3).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10429, fibreFilter_3_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10429)).all (fun x =>
        ((tList 2).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10429, fibreFilter_2_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10429)).all (fun x =>
        ((tList 6).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10429, fibreFilter_6_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10429)).all (fun x =>
        ((tList 5).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10429, fibreFilter_5_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10429)).all (fun x =>
        ((tList 1).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10429, fibreFilter_1_13364] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10429)).all (fun x =>
        ((tList 4).filter (wconf 13364)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10429, fibreFilter_4_13364] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK23 : addChunk23.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk23
  simp only [List.all_cons, List.all_nil, pointFibre184, pointFibre185, pointFibre186, pointFibre187, pointFibre188, pointFibre189, pointFibre190, pointFibre191] <;> rfl


end FalsifaiC7.TenSide
