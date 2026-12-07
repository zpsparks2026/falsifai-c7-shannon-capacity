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

private theorem pointFibre64 : (List.finRange 7).all (fibreOK (15685,6093)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15685)).all (fun x =>
        ((tList 0).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15685, fibreFilter_0_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15685)).all (fun x =>
        ((tList 3).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15685, fibreFilter_3_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15685)).all (fun x =>
        ((tList 2).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15685, fibreFilter_2_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15685)).all (fun x =>
        ((tList 6).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15685, fibreFilter_6_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15685)).all (fun x =>
        ((tList 5).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15685, fibreFilter_5_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15685)).all (fun x =>
        ((tList 1).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15685, fibreFilter_1_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15685)).all (fun x =>
        ((tList 4).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15685, fibreFilter_4_6093] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre65 : (List.finRange 7).all (fibreOK (16204,6093)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_6093] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 6093)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_6093] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre66 : (List.finRange 7).all (fibreOK (6494,6110)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_6110] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre67 : (List.finRange 7).all (fibreOK (10219,6110)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_6110] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre68 : (List.finRange 7).all (fibreOK (12864,6110)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_6110] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre69 : (List.finRange 7).all (fibreOK (13358,6110)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13358)).all (fun x =>
        ((tList 0).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13358, fibreFilter_0_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13358)).all (fun x =>
        ((tList 3).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13358, fibreFilter_3_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13358)).all (fun x =>
        ((tList 2).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13358, fibreFilter_2_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13358)).all (fun x =>
        ((tList 6).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13358, fibreFilter_6_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13358)).all (fun x =>
        ((tList 5).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13358, fibreFilter_5_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13358)).all (fun x =>
        ((tList 1).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13358, fibreFilter_1_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13358)).all (fun x =>
        ((tList 4).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13358, fibreFilter_4_6110] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre70 : (List.finRange 7).all (fibreOK (13677,6110)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13677)).all (fun x =>
        ((tList 0).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13677, fibreFilter_0_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13677)).all (fun x =>
        ((tList 3).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13677, fibreFilter_3_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13677)).all (fun x =>
        ((tList 2).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13677, fibreFilter_2_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13677)).all (fun x =>
        ((tList 6).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13677, fibreFilter_6_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13677)).all (fun x =>
        ((tList 5).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13677, fibreFilter_5_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13677)).all (fun x =>
        ((tList 1).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13677, fibreFilter_1_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13677)).all (fun x =>
        ((tList 4).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13677, fibreFilter_4_6110] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre71 : (List.finRange 7).all (fibreOK (14733,6110)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 14733)).all (fun x =>
        ((tList 0).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_14733, fibreFilter_0_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 14733)).all (fun x =>
        ((tList 3).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_14733, fibreFilter_3_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 14733)).all (fun x =>
        ((tList 2).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_14733, fibreFilter_2_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 14733)).all (fun x =>
        ((tList 6).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_14733, fibreFilter_6_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 14733)).all (fun x =>
        ((tList 5).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_14733, fibreFilter_5_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 14733)).all (fun x =>
        ((tList 1).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_14733, fibreFilter_1_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 14733)).all (fun x =>
        ((tList 4).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_14733, fibreFilter_4_6110] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK8 : addChunk8.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk8
  simp only [List.all_cons, List.all_nil, pointFibre64, pointFibre65, pointFibre66, pointFibre67, pointFibre68, pointFibre69, pointFibre70, pointFibre71] <;> rfl

private theorem pointFibre72 : (List.finRange 7).all (fibreOK (15643,6110)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15643)).all (fun x =>
        ((tList 0).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15643, fibreFilter_0_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15643)).all (fun x =>
        ((tList 3).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15643, fibreFilter_3_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15643)).all (fun x =>
        ((tList 2).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15643, fibreFilter_2_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15643)).all (fun x =>
        ((tList 6).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15643, fibreFilter_6_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15643)).all (fun x =>
        ((tList 5).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15643, fibreFilter_5_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15643)).all (fun x =>
        ((tList 1).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15643, fibreFilter_1_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15643)).all (fun x =>
        ((tList 4).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15643, fibreFilter_4_6110] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre73 : (List.finRange 7).all (fibreOK (15910,6110)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15910)).all (fun x =>
        ((tList 0).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15910, fibreFilter_0_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15910)).all (fun x =>
        ((tList 3).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15910, fibreFilter_3_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15910)).all (fun x =>
        ((tList 2).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15910, fibreFilter_2_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15910)).all (fun x =>
        ((tList 6).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15910, fibreFilter_6_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15910)).all (fun x =>
        ((tList 5).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15910, fibreFilter_5_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15910)).all (fun x =>
        ((tList 1).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15910, fibreFilter_1_6110] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15910)).all (fun x =>
        ((tList 4).filter (wconf 6110)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15910, fibreFilter_4_6110] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre74 : (List.finRange 7).all (fibreOK (221,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 221)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_221, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 221)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_221, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 221)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_221, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 221)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_221, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 221)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_221, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 221)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_221, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 221)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_221, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre75 : (List.finRange 7).all (fibreOK (1825,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 1825)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_1825, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 1825)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_1825, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 1825)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_1825, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 1825)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_1825, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 1825)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_1825, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 1825)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_1825, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 1825)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_1825, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre76 : (List.finRange 7).all (fibreOK (2182,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2182)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2182, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2182)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2182, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2182)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2182, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2182)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2182, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2182)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2182, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2182)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2182, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2182)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2182, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre77 : (List.finRange 7).all (fibreOK (3810,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 3810)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_3810, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 3810)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_3810, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 3810)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_3810, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 3810)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_3810, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 3810)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_3810, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 3810)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_3810, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 3810)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_3810, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre78 : (List.finRange 7).all (fibreOK (5408,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 5408)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_5408, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 5408)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_5408, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 5408)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_5408, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 5408)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_5408, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 5408)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_5408, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 5408)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_5408, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 5408)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_5408, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre79 : (List.finRange 7).all (fibreOK (6093,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6093)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6093, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6093)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6093, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6093)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6093, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6093)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6093, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6093)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6093, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6093)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6093, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6093)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6093, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK9 : addChunk9.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk9
  simp only [List.all_cons, List.all_nil, pointFibre72, pointFibre73, pointFibre74, pointFibre75, pointFibre76, pointFibre77, pointFibre78, pointFibre79] <;> rfl


end FalsifaiC7.TenSide
