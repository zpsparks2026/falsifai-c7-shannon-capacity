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

private theorem pointFibre48 : (List.finRange 7).all (fibreOK (12844,4092)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12844)).all (fun x =>
        ((tList 0).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12844, fibreFilter_0_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12844)).all (fun x =>
        ((tList 3).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12844, fibreFilter_3_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12844)).all (fun x =>
        ((tList 2).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12844, fibreFilter_2_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12844)).all (fun x =>
        ((tList 6).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12844, fibreFilter_6_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12844)).all (fun x =>
        ((tList 5).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12844, fibreFilter_5_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12844)).all (fun x =>
        ((tList 1).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12844, fibreFilter_1_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12844)).all (fun x =>
        ((tList 4).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12844, fibreFilter_4_4092] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre49 : (List.finRange 7).all (fibreOK (16046,4092)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16046)).all (fun x =>
        ((tList 0).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16046, fibreFilter_0_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16046)).all (fun x =>
        ((tList 3).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16046, fibreFilter_3_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16046)).all (fun x =>
        ((tList 2).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16046, fibreFilter_2_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16046)).all (fun x =>
        ((tList 6).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16046, fibreFilter_6_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16046)).all (fun x =>
        ((tList 5).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16046, fibreFilter_5_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16046)).all (fun x =>
        ((tList 1).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16046, fibreFilter_1_4092] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16046)).all (fun x =>
        ((tList 4).filter (wconf 4092)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16046, fibreFilter_4_4092] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre50 : (List.finRange 7).all (fibreOK (2385,5408)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_5408] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre51 : (List.finRange 7).all (fibreOK (6494,5408)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_5408] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre52 : (List.finRange 7).all (fibreOK (10219,5408)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_5408] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre53 : (List.finRange 7).all (fibreOK (12864,5408)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_5408] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre54 : (List.finRange 7).all (fibreOK (13358,5408)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13358)).all (fun x =>
        ((tList 0).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13358, fibreFilter_0_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13358)).all (fun x =>
        ((tList 3).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13358, fibreFilter_3_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13358)).all (fun x =>
        ((tList 2).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13358, fibreFilter_2_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13358)).all (fun x =>
        ((tList 6).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13358, fibreFilter_6_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13358)).all (fun x =>
        ((tList 5).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13358, fibreFilter_5_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13358)).all (fun x =>
        ((tList 1).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13358, fibreFilter_1_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13358)).all (fun x =>
        ((tList 4).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13358, fibreFilter_4_5408] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre55 : (List.finRange 7).all (fibreOK (13425,5408)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_5408] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK6 : addChunk6.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk6
  simp only [List.all_cons, List.all_nil, pointFibre48, pointFibre49, pointFibre50, pointFibre51, pointFibre52, pointFibre53, pointFibre54, pointFibre55] <;> rfl

private theorem pointFibre56 : (List.finRange 7).all (fibreOK (15643,5408)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15643)).all (fun x =>
        ((tList 0).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15643, fibreFilter_0_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15643)).all (fun x =>
        ((tList 3).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15643, fibreFilter_3_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15643)).all (fun x =>
        ((tList 2).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15643, fibreFilter_2_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15643)).all (fun x =>
        ((tList 6).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15643, fibreFilter_6_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15643)).all (fun x =>
        ((tList 5).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15643, fibreFilter_5_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15643)).all (fun x =>
        ((tList 1).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15643, fibreFilter_1_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15643)).all (fun x =>
        ((tList 4).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15643, fibreFilter_4_5408] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre57 : (List.finRange 7).all (fibreOK (16204,5408)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_5408] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 5408)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_5408] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre58 : (List.finRange 7).all (fibreOK (2385,6093)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_6093] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre59 : (List.finRange 7).all (fibreOK (4092,6093)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 4092)).all (fun x =>
        ((tList 0).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_4092, fibreFilter_0_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 4092)).all (fun x =>
        ((tList 3).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_4092, fibreFilter_3_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 4092)).all (fun x =>
        ((tList 2).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_4092, fibreFilter_2_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 4092)).all (fun x =>
        ((tList 6).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_4092, fibreFilter_6_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 4092)).all (fun x =>
        ((tList 5).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_4092, fibreFilter_5_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 4092)).all (fun x =>
        ((tList 1).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_4092, fibreFilter_1_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 4092)).all (fun x =>
        ((tList 4).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_4092, fibreFilter_4_6093] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre60 : (List.finRange 7).all (fibreOK (12277,6093)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12277)).all (fun x =>
        ((tList 0).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12277, fibreFilter_0_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12277)).all (fun x =>
        ((tList 3).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12277, fibreFilter_3_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12277)).all (fun x =>
        ((tList 2).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12277, fibreFilter_2_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12277)).all (fun x =>
        ((tList 6).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12277, fibreFilter_6_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12277)).all (fun x =>
        ((tList 5).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12277, fibreFilter_5_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12277)).all (fun x =>
        ((tList 1).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12277, fibreFilter_1_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12277)).all (fun x =>
        ((tList 4).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12277, fibreFilter_4_6093] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre61 : (List.finRange 7).all (fibreOK (13158,6093)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13158)).all (fun x =>
        ((tList 0).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13158, fibreFilter_0_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13158)).all (fun x =>
        ((tList 3).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13158, fibreFilter_3_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13158)).all (fun x =>
        ((tList 2).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13158, fibreFilter_2_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13158)).all (fun x =>
        ((tList 6).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13158, fibreFilter_6_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13158)).all (fun x =>
        ((tList 5).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13158, fibreFilter_5_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13158)).all (fun x =>
        ((tList 1).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13158, fibreFilter_1_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13158)).all (fun x =>
        ((tList 4).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13158, fibreFilter_4_6093] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre62 : (List.finRange 7).all (fibreOK (13364,6093)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13364)).all (fun x =>
        ((tList 0).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13364, fibreFilter_0_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13364)).all (fun x =>
        ((tList 3).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13364, fibreFilter_3_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13364)).all (fun x =>
        ((tList 2).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13364, fibreFilter_2_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13364)).all (fun x =>
        ((tList 6).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13364, fibreFilter_6_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13364)).all (fun x =>
        ((tList 5).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13364, fibreFilter_5_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13364)).all (fun x =>
        ((tList 1).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13364, fibreFilter_1_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13364)).all (fun x =>
        ((tList 4).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13364, fibreFilter_4_6093] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre63 : (List.finRange 7).all (fibreOK (13425,6093)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_6093] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK7 : addChunk7.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk7
  simp only [List.all_cons, List.all_nil, pointFibre56, pointFibre57, pointFibre58, pointFibre59, pointFibre60, pointFibre61, pointFibre62, pointFibre63] <;> rfl


end FalsifaiC7.TenSide
