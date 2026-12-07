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

private theorem pointFibre0 : (List.finRange 7).all (fibreOK (2385,221)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_221] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre1 : (List.finRange 7).all (fibreOK (6494,221)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_221] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre2 : (List.finRange 7).all (fibreOK (10219,221)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_221] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre3 : (List.finRange 7).all (fibreOK (12864,221)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_221] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre4 : (List.finRange 7).all (fibreOK (13364,221)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13364)).all (fun x =>
        ((tList 0).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13364, fibreFilter_0_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13364)).all (fun x =>
        ((tList 3).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13364, fibreFilter_3_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13364)).all (fun x =>
        ((tList 2).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13364, fibreFilter_2_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13364)).all (fun x =>
        ((tList 6).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13364, fibreFilter_6_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13364)).all (fun x =>
        ((tList 5).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13364, fibreFilter_5_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13364)).all (fun x =>
        ((tList 1).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13364, fibreFilter_1_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13364)).all (fun x =>
        ((tList 4).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13364, fibreFilter_4_221] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre5 : (List.finRange 7).all (fibreOK (13425,221)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_221] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre6 : (List.finRange 7).all (fibreOK (15685,221)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15685)).all (fun x =>
        ((tList 0).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15685, fibreFilter_0_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15685)).all (fun x =>
        ((tList 3).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15685, fibreFilter_3_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15685)).all (fun x =>
        ((tList 2).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15685, fibreFilter_2_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15685)).all (fun x =>
        ((tList 6).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15685, fibreFilter_6_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15685)).all (fun x =>
        ((tList 5).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15685, fibreFilter_5_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15685)).all (fun x =>
        ((tList 1).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15685, fibreFilter_1_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15685)).all (fun x =>
        ((tList 4).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15685, fibreFilter_4_221] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre7 : (List.finRange 7).all (fibreOK (16204,221)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_221] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 221)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_221] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK0 : addChunk0.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk0
  simp only [List.all_cons, List.all_nil, pointFibre0, pointFibre1, pointFibre2, pointFibre3, pointFibre4, pointFibre5, pointFibre6, pointFibre7] <;> rfl

private theorem pointFibre8 : (List.finRange 7).all (fibreOK (2385,1825)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_1825] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre9 : (List.finRange 7).all (fibreOK (6494,1825)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_1825] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre10 : (List.finRange 7).all (fibreOK (10219,1825)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_1825] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre11 : (List.finRange 7).all (fibreOK (12864,1825)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_1825] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre12 : (List.finRange 7).all (fibreOK (13358,1825)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13358)).all (fun x =>
        ((tList 0).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13358, fibreFilter_0_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13358)).all (fun x =>
        ((tList 3).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13358, fibreFilter_3_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13358)).all (fun x =>
        ((tList 2).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13358, fibreFilter_2_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13358)).all (fun x =>
        ((tList 6).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13358, fibreFilter_6_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13358)).all (fun x =>
        ((tList 5).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13358, fibreFilter_5_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13358)).all (fun x =>
        ((tList 1).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13358, fibreFilter_1_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13358)).all (fun x =>
        ((tList 4).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13358, fibreFilter_4_1825] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre13 : (List.finRange 7).all (fibreOK (13425,1825)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_1825] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre14 : (List.finRange 7).all (fibreOK (15685,1825)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15685)).all (fun x =>
        ((tList 0).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15685, fibreFilter_0_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15685)).all (fun x =>
        ((tList 3).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15685, fibreFilter_3_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15685)).all (fun x =>
        ((tList 2).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15685, fibreFilter_2_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15685)).all (fun x =>
        ((tList 6).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15685, fibreFilter_6_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15685)).all (fun x =>
        ((tList 5).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15685, fibreFilter_5_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15685)).all (fun x =>
        ((tList 1).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15685, fibreFilter_1_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15685)).all (fun x =>
        ((tList 4).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15685, fibreFilter_4_1825] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre15 : (List.finRange 7).all (fibreOK (16204,1825)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_1825] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 1825)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_1825] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK1 : addChunk1.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk1
  simp only [List.all_cons, List.all_nil, pointFibre8, pointFibre9, pointFibre10, pointFibre11, pointFibre12, pointFibre13, pointFibre14, pointFibre15] <;> rfl


end FalsifaiC7.TenSide
