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

private theorem pointFibre240 : (List.finRange 7).all (fibreOK (6093,15910)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6093)).all (fun x =>
        ((tList 0).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6093, fibreFilter_0_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6093)).all (fun x =>
        ((tList 3).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6093, fibreFilter_3_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6093)).all (fun x =>
        ((tList 2).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6093, fibreFilter_2_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6093)).all (fun x =>
        ((tList 6).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6093, fibreFilter_6_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6093)).all (fun x =>
        ((tList 5).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6093, fibreFilter_5_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6093)).all (fun x =>
        ((tList 1).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6093, fibreFilter_1_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6093)).all (fun x =>
        ((tList 4).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6093, fibreFilter_4_15910] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre241 : (List.finRange 7).all (fibreOK (15822,15910)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15822)).all (fun x =>
        ((tList 0).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15822, fibreFilter_0_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15822)).all (fun x =>
        ((tList 3).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15822, fibreFilter_3_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15822)).all (fun x =>
        ((tList 2).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15822, fibreFilter_2_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15822)).all (fun x =>
        ((tList 6).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15822, fibreFilter_6_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15822)).all (fun x =>
        ((tList 5).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15822, fibreFilter_5_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15822)).all (fun x =>
        ((tList 1).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15822, fibreFilter_1_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15822)).all (fun x =>
        ((tList 4).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15822, fibreFilter_4_15910] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre242 : (List.finRange 7).all (fibreOK (6494,16046)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_16046] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre243 : (List.finRange 7).all (fibreOK (10219,16046)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_16046] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre244 : (List.finRange 7).all (fibreOK (12864,16046)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_16046] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre245 : (List.finRange 7).all (fibreOK (13358,16046)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13358)).all (fun x =>
        ((tList 0).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13358, fibreFilter_0_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13358)).all (fun x =>
        ((tList 3).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13358, fibreFilter_3_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13358)).all (fun x =>
        ((tList 2).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13358, fibreFilter_2_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13358)).all (fun x =>
        ((tList 6).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13358, fibreFilter_6_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13358)).all (fun x =>
        ((tList 5).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13358, fibreFilter_5_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13358)).all (fun x =>
        ((tList 1).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13358, fibreFilter_1_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13358)).all (fun x =>
        ((tList 4).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13358, fibreFilter_4_16046] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre246 : (List.finRange 7).all (fibreOK (13677,16046)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13677)).all (fun x =>
        ((tList 0).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13677, fibreFilter_0_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13677)).all (fun x =>
        ((tList 3).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13677, fibreFilter_3_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13677)).all (fun x =>
        ((tList 2).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13677, fibreFilter_2_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13677)).all (fun x =>
        ((tList 6).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13677, fibreFilter_6_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13677)).all (fun x =>
        ((tList 5).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13677, fibreFilter_5_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13677)).all (fun x =>
        ((tList 1).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13677, fibreFilter_1_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13677)).all (fun x =>
        ((tList 4).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13677, fibreFilter_4_16046] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre247 : (List.finRange 7).all (fibreOK (14733,16046)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 14733)).all (fun x =>
        ((tList 0).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_14733, fibreFilter_0_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 14733)).all (fun x =>
        ((tList 3).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_14733, fibreFilter_3_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 14733)).all (fun x =>
        ((tList 2).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_14733, fibreFilter_2_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 14733)).all (fun x =>
        ((tList 6).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_14733, fibreFilter_6_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 14733)).all (fun x =>
        ((tList 5).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_14733, fibreFilter_5_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 14733)).all (fun x =>
        ((tList 1).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_14733, fibreFilter_1_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 14733)).all (fun x =>
        ((tList 4).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_14733, fibreFilter_4_16046] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK30 : addChunk30.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk30
  simp only [List.all_cons, List.all_nil, pointFibre240, pointFibre241, pointFibre242, pointFibre243, pointFibre244, pointFibre245, pointFibre246, pointFibre247] <;> rfl

private theorem pointFibre248 : (List.finRange 7).all (fibreOK (15643,16046)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15643)).all (fun x =>
        ((tList 0).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15643, fibreFilter_0_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15643)).all (fun x =>
        ((tList 3).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15643, fibreFilter_3_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15643)).all (fun x =>
        ((tList 2).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15643, fibreFilter_2_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15643)).all (fun x =>
        ((tList 6).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15643, fibreFilter_6_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15643)).all (fun x =>
        ((tList 5).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15643, fibreFilter_5_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15643)).all (fun x =>
        ((tList 1).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15643, fibreFilter_1_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15643)).all (fun x =>
        ((tList 4).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15643, fibreFilter_4_16046] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre249 : (List.finRange 7).all (fibreOK (15910,16046)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15910)).all (fun x =>
        ((tList 0).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15910, fibreFilter_0_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15910)).all (fun x =>
        ((tList 3).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15910, fibreFilter_3_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15910)).all (fun x =>
        ((tList 2).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15910, fibreFilter_2_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15910)).all (fun x =>
        ((tList 6).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15910, fibreFilter_6_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15910)).all (fun x =>
        ((tList 5).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15910, fibreFilter_5_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15910)).all (fun x =>
        ((tList 1).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15910, fibreFilter_1_16046] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15910)).all (fun x =>
        ((tList 4).filter (wconf 16046)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15910, fibreFilter_4_16046] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre250 : (List.finRange 7).all (fibreOK (2385,16125)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_16125] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre251 : (List.finRange 7).all (fibreOK (6494,16125)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_16125] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre252 : (List.finRange 7).all (fibreOK (10219,16125)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_16125] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre253 : (List.finRange 7).all (fibreOK (12864,16125)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_16125] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre254 : (List.finRange 7).all (fibreOK (13364,16125)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13364)).all (fun x =>
        ((tList 0).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13364, fibreFilter_0_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13364)).all (fun x =>
        ((tList 3).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13364, fibreFilter_3_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13364)).all (fun x =>
        ((tList 2).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13364, fibreFilter_2_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13364)).all (fun x =>
        ((tList 6).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13364, fibreFilter_6_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13364)).all (fun x =>
        ((tList 5).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13364, fibreFilter_5_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13364)).all (fun x =>
        ((tList 1).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13364, fibreFilter_1_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13364)).all (fun x =>
        ((tList 4).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13364, fibreFilter_4_16125] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre255 : (List.finRange 7).all (fibreOK (13425,16125)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_16125] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK31 : addChunk31.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk31
  simp only [List.all_cons, List.all_nil, pointFibre248, pointFibre249, pointFibre250, pointFibre251, pointFibre252, pointFibre253, pointFibre254, pointFibre255] <;> rfl


end FalsifaiC7.TenSide
