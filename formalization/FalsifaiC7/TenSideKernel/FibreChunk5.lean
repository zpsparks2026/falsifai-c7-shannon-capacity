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

private theorem pointFibre80 : (List.finRange 7).all (fibreOK (6846,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6846)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6846, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6846)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6846, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6846)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6846, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6846)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6846, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6846)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6846, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6846)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6846, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6846)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6846, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre81 : (List.finRange 7).all (fibreOK (9681,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 9681)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_9681, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 9681)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_9681, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 9681)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_9681, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 9681)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_9681, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 9681)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_9681, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 9681)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_9681, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 9681)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_9681, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre82 : (List.finRange 7).all (fibreOK (10429,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10429)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10429, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10429)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10429, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10429)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10429, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10429)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10429, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10429)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10429, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10429)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10429, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10429)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10429, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre83 : (List.finRange 7).all (fibreOK (10845,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10845)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10845, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10845)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10845, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10845)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10845, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10845)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10845, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10845)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10845, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10845)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10845, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10845)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10845, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre84 : (List.finRange 7).all (fibreOK (12888,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12888)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12888, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12888)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12888, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12888)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12888, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12888)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12888, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12888)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12888, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12888)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12888, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12888)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12888, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre85 : (List.finRange 7).all (fibreOK (15822,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15822)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15822, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15822)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15822, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15822)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15822, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15822)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15822, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15822)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15822, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15822)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15822, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15822)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15822, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre86 : (List.finRange 7).all (fibreOK (16125,6494)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16125)).all (fun x =>
        ((tList 0).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16125, fibreFilter_0_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16125)).all (fun x =>
        ((tList 3).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16125, fibreFilter_3_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16125)).all (fun x =>
        ((tList 2).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16125, fibreFilter_2_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16125)).all (fun x =>
        ((tList 6).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16125, fibreFilter_6_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16125)).all (fun x =>
        ((tList 5).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16125, fibreFilter_5_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16125)).all (fun x =>
        ((tList 1).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16125, fibreFilter_1_6494] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16125)).all (fun x =>
        ((tList 4).filter (wconf 6494)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16125, fibreFilter_4_6494] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre87 : (List.finRange 7).all (fibreOK (2385,6846)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_6846] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK10 : addChunk10.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk10
  simp only [List.all_cons, List.all_nil, pointFibre80, pointFibre81, pointFibre82, pointFibre83, pointFibre84, pointFibre85, pointFibre86, pointFibre87] <;> rfl

private theorem pointFibre88 : (List.finRange 7).all (fibreOK (6494,6846)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_6846] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre89 : (List.finRange 7).all (fibreOK (10219,6846)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_6846] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre90 : (List.finRange 7).all (fibreOK (12864,6846)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_6846] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre91 : (List.finRange 7).all (fibreOK (13358,6846)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13358)).all (fun x =>
        ((tList 0).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13358, fibreFilter_0_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13358)).all (fun x =>
        ((tList 3).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13358, fibreFilter_3_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13358)).all (fun x =>
        ((tList 2).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13358, fibreFilter_2_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13358)).all (fun x =>
        ((tList 6).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13358, fibreFilter_6_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13358)).all (fun x =>
        ((tList 5).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13358, fibreFilter_5_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13358)).all (fun x =>
        ((tList 1).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13358, fibreFilter_1_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13358)).all (fun x =>
        ((tList 4).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13358, fibreFilter_4_6846] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre92 : (List.finRange 7).all (fibreOK (13425,6846)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_6846] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre93 : (List.finRange 7).all (fibreOK (15643,6846)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15643)).all (fun x =>
        ((tList 0).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15643, fibreFilter_0_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15643)).all (fun x =>
        ((tList 3).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15643, fibreFilter_3_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15643)).all (fun x =>
        ((tList 2).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15643, fibreFilter_2_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15643)).all (fun x =>
        ((tList 6).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15643, fibreFilter_6_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15643)).all (fun x =>
        ((tList 5).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15643, fibreFilter_5_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15643)).all (fun x =>
        ((tList 1).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15643, fibreFilter_1_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15643)).all (fun x =>
        ((tList 4).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15643, fibreFilter_4_6846] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre94 : (List.finRange 7).all (fibreOK (16204,6846)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_6846] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 6846)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_6846] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre95 : (List.finRange 7).all (fibreOK (6494,7525)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 7525)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_7525] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 7525)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_7525] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 7525)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_7525] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 7525)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_7525] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 7525)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_7525] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 7525)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_7525] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 7525)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_7525] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK11 : addChunk11.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk11
  simp only [List.all_cons, List.all_nil, pointFibre88, pointFibre89, pointFibre90, pointFibre91, pointFibre92, pointFibre93, pointFibre94, pointFibre95] <;> rfl


end FalsifaiC7.TenSide
