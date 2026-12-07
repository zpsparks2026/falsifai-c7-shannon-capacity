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

private theorem pointFibre128 : (List.finRange 7).all (fibreOK (13358,10429)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13358)).all (fun x =>
        ((tList 0).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13358, fibreFilter_0_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13358)).all (fun x =>
        ((tList 3).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13358, fibreFilter_3_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13358)).all (fun x =>
        ((tList 2).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13358, fibreFilter_2_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13358)).all (fun x =>
        ((tList 6).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13358, fibreFilter_6_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13358)).all (fun x =>
        ((tList 5).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13358, fibreFilter_5_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13358)).all (fun x =>
        ((tList 1).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13358, fibreFilter_1_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13358)).all (fun x =>
        ((tList 4).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13358, fibreFilter_4_10429] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre129 : (List.finRange 7).all (fibreOK (13425,10429)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_10429] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre130 : (List.finRange 7).all (fibreOK (15643,10429)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15643)).all (fun x =>
        ((tList 0).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15643, fibreFilter_0_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15643)).all (fun x =>
        ((tList 3).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15643, fibreFilter_3_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15643)).all (fun x =>
        ((tList 2).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15643, fibreFilter_2_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15643)).all (fun x =>
        ((tList 6).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15643, fibreFilter_6_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15643)).all (fun x =>
        ((tList 5).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15643, fibreFilter_5_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15643)).all (fun x =>
        ((tList 1).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15643, fibreFilter_1_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15643)).all (fun x =>
        ((tList 4).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15643, fibreFilter_4_10429] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre131 : (List.finRange 7).all (fibreOK (16204,10429)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_10429] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre132 : (List.finRange 7).all (fibreOK (2385,10845)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_10845] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre133 : (List.finRange 7).all (fibreOK (6494,10845)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_10845] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre134 : (List.finRange 7).all (fibreOK (10219,10845)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_10845] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre135 : (List.finRange 7).all (fibreOK (12864,10845)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_10845] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK16 : addChunk16.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk16
  simp only [List.all_cons, List.all_nil, pointFibre128, pointFibre129, pointFibre130, pointFibre131, pointFibre132, pointFibre133, pointFibre134, pointFibre135] <;> rfl

private theorem pointFibre136 : (List.finRange 7).all (fibreOK (13358,10845)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13358)).all (fun x =>
        ((tList 0).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13358, fibreFilter_0_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13358)).all (fun x =>
        ((tList 3).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13358, fibreFilter_3_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13358)).all (fun x =>
        ((tList 2).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13358, fibreFilter_2_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13358)).all (fun x =>
        ((tList 6).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13358, fibreFilter_6_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13358)).all (fun x =>
        ((tList 5).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13358, fibreFilter_5_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13358)).all (fun x =>
        ((tList 1).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13358, fibreFilter_1_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13358)).all (fun x =>
        ((tList 4).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13358, fibreFilter_4_10845] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre137 : (List.finRange 7).all (fibreOK (13425,10845)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_10845] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre138 : (List.finRange 7).all (fibreOK (15643,10845)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15643)).all (fun x =>
        ((tList 0).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15643, fibreFilter_0_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15643)).all (fun x =>
        ((tList 3).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15643, fibreFilter_3_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15643)).all (fun x =>
        ((tList 2).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15643, fibreFilter_2_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15643)).all (fun x =>
        ((tList 6).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15643, fibreFilter_6_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15643)).all (fun x =>
        ((tList 5).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15643, fibreFilter_5_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15643)).all (fun x =>
        ((tList 1).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15643, fibreFilter_1_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15643)).all (fun x =>
        ((tList 4).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15643, fibreFilter_4_10845] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre139 : (List.finRange 7).all (fibreOK (16204,10845)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_10845] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 10845)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_10845] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre140 : (List.finRange 7).all (fibreOK (6110,12277)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6110)).all (fun x =>
        ((tList 0).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6110, fibreFilter_0_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6110)).all (fun x =>
        ((tList 3).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6110, fibreFilter_3_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6110)).all (fun x =>
        ((tList 2).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6110, fibreFilter_2_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6110)).all (fun x =>
        ((tList 6).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6110, fibreFilter_6_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6110)).all (fun x =>
        ((tList 5).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6110, fibreFilter_5_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6110)).all (fun x =>
        ((tList 1).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6110, fibreFilter_1_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6110)).all (fun x =>
        ((tList 4).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6110, fibreFilter_4_12277] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre141 : (List.finRange 7).all (fibreOK (7525,12277)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 7525)).all (fun x =>
        ((tList 0).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_7525, fibreFilter_0_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 7525)).all (fun x =>
        ((tList 3).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_7525, fibreFilter_3_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 7525)).all (fun x =>
        ((tList 2).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_7525, fibreFilter_2_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 7525)).all (fun x =>
        ((tList 6).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_7525, fibreFilter_6_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 7525)).all (fun x =>
        ((tList 5).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_7525, fibreFilter_5_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 7525)).all (fun x =>
        ((tList 1).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_7525, fibreFilter_1_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 7525)).all (fun x =>
        ((tList 4).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_7525, fibreFilter_4_12277] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre142 : (List.finRange 7).all (fibreOK (12844,12277)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12844)).all (fun x =>
        ((tList 0).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12844, fibreFilter_0_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12844)).all (fun x =>
        ((tList 3).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12844, fibreFilter_3_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12844)).all (fun x =>
        ((tList 2).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12844, fibreFilter_2_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12844)).all (fun x =>
        ((tList 6).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12844, fibreFilter_6_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12844)).all (fun x =>
        ((tList 5).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12844, fibreFilter_5_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12844)).all (fun x =>
        ((tList 1).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12844, fibreFilter_1_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12844)).all (fun x =>
        ((tList 4).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12844, fibreFilter_4_12277] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre143 : (List.finRange 7).all (fibreOK (16046,12277)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16046)).all (fun x =>
        ((tList 0).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16046, fibreFilter_0_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16046)).all (fun x =>
        ((tList 3).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16046, fibreFilter_3_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16046)).all (fun x =>
        ((tList 2).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16046, fibreFilter_2_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16046)).all (fun x =>
        ((tList 6).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16046, fibreFilter_6_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16046)).all (fun x =>
        ((tList 5).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16046, fibreFilter_5_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16046)).all (fun x =>
        ((tList 1).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16046, fibreFilter_1_12277] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16046)).all (fun x =>
        ((tList 4).filter (wconf 12277)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16046, fibreFilter_4_12277] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK17 : addChunk17.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk17
  simp only [List.all_cons, List.all_nil, pointFibre136, pointFibre137, pointFibre138, pointFibre139, pointFibre140, pointFibre141, pointFibre142, pointFibre143] <;> rfl


end FalsifaiC7.TenSide
