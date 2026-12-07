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

private theorem pointFibre224 : (List.finRange 7).all (fibreOK (16125,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16125)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16125, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16125)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16125, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16125)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16125, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16125)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16125, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16125)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16125, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16125)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16125, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16125)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16125, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre225 : (List.finRange 7).all (fibreOK (6110,15685)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6110)).all (fun x =>
        ((tList 0).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6110, fibreFilter_0_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6110)).all (fun x =>
        ((tList 3).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6110, fibreFilter_3_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6110)).all (fun x =>
        ((tList 2).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6110, fibreFilter_2_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6110)).all (fun x =>
        ((tList 6).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6110, fibreFilter_6_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6110)).all (fun x =>
        ((tList 5).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6110, fibreFilter_5_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6110)).all (fun x =>
        ((tList 1).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6110, fibreFilter_1_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6110)).all (fun x =>
        ((tList 4).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6110, fibreFilter_4_15685] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre226 : (List.finRange 7).all (fibreOK (7525,15685)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 7525)).all (fun x =>
        ((tList 0).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_7525, fibreFilter_0_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 7525)).all (fun x =>
        ((tList 3).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_7525, fibreFilter_3_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 7525)).all (fun x =>
        ((tList 2).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_7525, fibreFilter_2_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 7525)).all (fun x =>
        ((tList 6).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_7525, fibreFilter_6_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 7525)).all (fun x =>
        ((tList 5).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_7525, fibreFilter_5_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 7525)).all (fun x =>
        ((tList 1).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_7525, fibreFilter_1_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 7525)).all (fun x =>
        ((tList 4).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_7525, fibreFilter_4_15685] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre227 : (List.finRange 7).all (fibreOK (9681,15685)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 9681)).all (fun x =>
        ((tList 0).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_9681, fibreFilter_0_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 9681)).all (fun x =>
        ((tList 3).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_9681, fibreFilter_3_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 9681)).all (fun x =>
        ((tList 2).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_9681, fibreFilter_2_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 9681)).all (fun x =>
        ((tList 6).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_9681, fibreFilter_6_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 9681)).all (fun x =>
        ((tList 5).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_9681, fibreFilter_5_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 9681)).all (fun x =>
        ((tList 1).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_9681, fibreFilter_1_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 9681)).all (fun x =>
        ((tList 4).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_9681, fibreFilter_4_15685] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre228 : (List.finRange 7).all (fibreOK (10429,15685)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10429)).all (fun x =>
        ((tList 0).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10429, fibreFilter_0_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10429)).all (fun x =>
        ((tList 3).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10429, fibreFilter_3_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10429)).all (fun x =>
        ((tList 2).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10429, fibreFilter_2_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10429)).all (fun x =>
        ((tList 6).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10429, fibreFilter_6_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10429)).all (fun x =>
        ((tList 5).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10429, fibreFilter_5_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10429)).all (fun x =>
        ((tList 1).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10429, fibreFilter_1_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10429)).all (fun x =>
        ((tList 4).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10429, fibreFilter_4_15685] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre229 : (List.finRange 7).all (fibreOK (12844,15685)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12844)).all (fun x =>
        ((tList 0).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12844, fibreFilter_0_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12844)).all (fun x =>
        ((tList 3).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12844, fibreFilter_3_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12844)).all (fun x =>
        ((tList 2).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12844, fibreFilter_2_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12844)).all (fun x =>
        ((tList 6).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12844, fibreFilter_6_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12844)).all (fun x =>
        ((tList 5).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12844, fibreFilter_5_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12844)).all (fun x =>
        ((tList 1).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12844, fibreFilter_1_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12844)).all (fun x =>
        ((tList 4).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12844, fibreFilter_4_15685] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre230 : (List.finRange 7).all (fibreOK (16046,15685)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16046)).all (fun x =>
        ((tList 0).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16046, fibreFilter_0_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16046)).all (fun x =>
        ((tList 3).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16046, fibreFilter_3_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16046)).all (fun x =>
        ((tList 2).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16046, fibreFilter_2_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16046)).all (fun x =>
        ((tList 6).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16046, fibreFilter_6_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16046)).all (fun x =>
        ((tList 5).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16046, fibreFilter_5_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16046)).all (fun x =>
        ((tList 1).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16046, fibreFilter_1_15685] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16046)).all (fun x =>
        ((tList 4).filter (wconf 15685)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16046, fibreFilter_4_15685] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre231 : (List.finRange 7).all (fibreOK (2385,15822)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_15822] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK28 : addChunk28.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk28
  simp only [List.all_cons, List.all_nil, pointFibre224, pointFibre225, pointFibre226, pointFibre227, pointFibre228, pointFibre229, pointFibre230, pointFibre231] <;> rfl

private theorem pointFibre232 : (List.finRange 7).all (fibreOK (4092,15822)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 4092)).all (fun x =>
        ((tList 0).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_4092, fibreFilter_0_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 4092)).all (fun x =>
        ((tList 3).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_4092, fibreFilter_3_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 4092)).all (fun x =>
        ((tList 2).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_4092, fibreFilter_2_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 4092)).all (fun x =>
        ((tList 6).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_4092, fibreFilter_6_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 4092)).all (fun x =>
        ((tList 5).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_4092, fibreFilter_5_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 4092)).all (fun x =>
        ((tList 1).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_4092, fibreFilter_1_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 4092)).all (fun x =>
        ((tList 4).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_4092, fibreFilter_4_15822] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre233 : (List.finRange 7).all (fibreOK (12277,15822)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12277)).all (fun x =>
        ((tList 0).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12277, fibreFilter_0_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12277)).all (fun x =>
        ((tList 3).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12277, fibreFilter_3_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12277)).all (fun x =>
        ((tList 2).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12277, fibreFilter_2_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12277)).all (fun x =>
        ((tList 6).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12277, fibreFilter_6_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12277)).all (fun x =>
        ((tList 5).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12277, fibreFilter_5_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12277)).all (fun x =>
        ((tList 1).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12277, fibreFilter_1_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12277)).all (fun x =>
        ((tList 4).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12277, fibreFilter_4_15822] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre234 : (List.finRange 7).all (fibreOK (13158,15822)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13158)).all (fun x =>
        ((tList 0).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13158, fibreFilter_0_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13158)).all (fun x =>
        ((tList 3).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13158, fibreFilter_3_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13158)).all (fun x =>
        ((tList 2).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13158, fibreFilter_2_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13158)).all (fun x =>
        ((tList 6).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13158, fibreFilter_6_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13158)).all (fun x =>
        ((tList 5).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13158, fibreFilter_5_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13158)).all (fun x =>
        ((tList 1).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13158, fibreFilter_1_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13158)).all (fun x =>
        ((tList 4).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13158, fibreFilter_4_15822] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre235 : (List.finRange 7).all (fibreOK (13364,15822)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13364)).all (fun x =>
        ((tList 0).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13364, fibreFilter_0_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13364)).all (fun x =>
        ((tList 3).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13364, fibreFilter_3_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13364)).all (fun x =>
        ((tList 2).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13364, fibreFilter_2_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13364)).all (fun x =>
        ((tList 6).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13364, fibreFilter_6_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13364)).all (fun x =>
        ((tList 5).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13364, fibreFilter_5_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13364)).all (fun x =>
        ((tList 1).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13364, fibreFilter_1_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13364)).all (fun x =>
        ((tList 4).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13364, fibreFilter_4_15822] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre236 : (List.finRange 7).all (fibreOK (13425,15822)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_15822] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre237 : (List.finRange 7).all (fibreOK (15685,15822)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15685)).all (fun x =>
        ((tList 0).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15685, fibreFilter_0_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15685)).all (fun x =>
        ((tList 3).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15685, fibreFilter_3_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15685)).all (fun x =>
        ((tList 2).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15685, fibreFilter_2_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15685)).all (fun x =>
        ((tList 6).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15685, fibreFilter_6_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15685)).all (fun x =>
        ((tList 5).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15685, fibreFilter_5_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15685)).all (fun x =>
        ((tList 1).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15685, fibreFilter_1_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15685)).all (fun x =>
        ((tList 4).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15685, fibreFilter_4_15822] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre238 : (List.finRange 7).all (fibreOK (16204,15822)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_15822] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 15822)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_15822] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre239 : (List.finRange 7).all (fibreOK (2182,15910)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2182)).all (fun x =>
        ((tList 0).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2182, fibreFilter_0_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2182)).all (fun x =>
        ((tList 3).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2182, fibreFilter_3_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2182)).all (fun x =>
        ((tList 2).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2182, fibreFilter_2_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2182)).all (fun x =>
        ((tList 6).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2182, fibreFilter_6_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2182)).all (fun x =>
        ((tList 5).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2182, fibreFilter_5_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2182)).all (fun x =>
        ((tList 1).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2182, fibreFilter_1_15910] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2182)).all (fun x =>
        ((tList 4).filter (wconf 15910)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2182, fibreFilter_4_15910] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK29 : addChunk29.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk29
  simp only [List.all_cons, List.all_nil, pointFibre232, pointFibre233, pointFibre234, pointFibre235, pointFibre236, pointFibre237, pointFibre238, pointFibre239] <;> rfl


end FalsifaiC7.TenSide
