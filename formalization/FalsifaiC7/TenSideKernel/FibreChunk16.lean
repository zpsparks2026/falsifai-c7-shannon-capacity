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

private theorem pointFibre256 : (List.finRange 7).all (fibreOK (15685,16125)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15685)).all (fun x =>
        ((tList 0).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15685, fibreFilter_0_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15685)).all (fun x =>
        ((tList 3).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15685, fibreFilter_3_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15685)).all (fun x =>
        ((tList 2).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15685, fibreFilter_2_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15685)).all (fun x =>
        ((tList 6).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15685, fibreFilter_6_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15685)).all (fun x =>
        ((tList 5).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15685, fibreFilter_5_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15685)).all (fun x =>
        ((tList 1).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15685, fibreFilter_1_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15685)).all (fun x =>
        ((tList 4).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15685, fibreFilter_4_16125] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre257 : (List.finRange 7).all (fibreOK (16204,16125)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_16125] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 16125)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_16125] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre258 : (List.finRange 7).all (fibreOK (221,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 221)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_221, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 221)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_221, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 221)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_221, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 221)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_221, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 221)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_221, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 221)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_221, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 221)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_221, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre259 : (List.finRange 7).all (fibreOK (1825,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 1825)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_1825, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 1825)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_1825, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 1825)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_1825, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 1825)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_1825, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 1825)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_1825, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 1825)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_1825, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 1825)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_1825, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre260 : (List.finRange 7).all (fibreOK (3810,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 3810)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_3810, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 3810)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_3810, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 3810)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_3810, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 3810)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_3810, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 3810)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_3810, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 3810)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_3810, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 3810)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_3810, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre261 : (List.finRange 7).all (fibreOK (5408,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 5408)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_5408, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 5408)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_5408, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 5408)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_5408, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 5408)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_5408, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 5408)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_5408, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 5408)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_5408, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 5408)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_5408, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre262 : (List.finRange 7).all (fibreOK (6110,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6110)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6110, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6110)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6110, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6110)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6110, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6110)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6110, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6110)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6110, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6110)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6110, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6110)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6110, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre263 : (List.finRange 7).all (fibreOK (6846,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6846)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6846, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6846)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6846, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6846)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6846, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6846)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6846, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6846)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6846, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6846)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6846, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6846)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6846, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK32 : addChunk32.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk32
  simp only [List.all_cons, List.all_nil, pointFibre256, pointFibre257, pointFibre258, pointFibre259, pointFibre260, pointFibre261, pointFibre262, pointFibre263] <;> rfl

private theorem pointFibre264 : (List.finRange 7).all (fibreOK (7525,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 7525)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_7525, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 7525)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_7525, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 7525)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_7525, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 7525)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_7525, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 7525)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_7525, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 7525)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_7525, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 7525)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_7525, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre265 : (List.finRange 7).all (fibreOK (9681,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 9681)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_9681, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 9681)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_9681, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 9681)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_9681, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 9681)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_9681, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 9681)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_9681, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 9681)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_9681, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 9681)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_9681, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre266 : (List.finRange 7).all (fibreOK (10429,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10429)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10429, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10429)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10429, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10429)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10429, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10429)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10429, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10429)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10429, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10429)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10429, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10429)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10429, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre267 : (List.finRange 7).all (fibreOK (10845,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10845)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10845, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10845)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10845, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10845)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10845, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10845)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10845, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10845)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10845, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10845)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10845, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10845)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10845, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre268 : (List.finRange 7).all (fibreOK (12844,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12844)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12844, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12844)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12844, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12844)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12844, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12844)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12844, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12844)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12844, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12844)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12844, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12844)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12844, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre269 : (List.finRange 7).all (fibreOK (12888,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12888)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12888, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12888)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12888, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12888)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12888, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12888)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12888, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12888)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12888, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12888)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12888, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12888)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12888, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre270 : (List.finRange 7).all (fibreOK (16046,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16046)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16046, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16046)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16046, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16046)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16046, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16046)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16046, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16046)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16046, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16046)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16046, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16046)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16046, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre271 : (List.finRange 7).all (fibreOK (16125,16204)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16125)).all (fun x =>
        ((tList 0).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16125, fibreFilter_0_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16125)).all (fun x =>
        ((tList 3).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16125, fibreFilter_3_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16125)).all (fun x =>
        ((tList 2).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16125, fibreFilter_2_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16125)).all (fun x =>
        ((tList 6).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16125, fibreFilter_6_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16125)).all (fun x =>
        ((tList 5).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16125, fibreFilter_5_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16125)).all (fun x =>
        ((tList 1).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16125, fibreFilter_1_16204] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16125)).all (fun x =>
        ((tList 4).filter (wconf 16204)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16125, fibreFilter_4_16204] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK33 : addChunk33.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk33
  simp only [List.all_cons, List.all_nil, pointFibre264, pointFibre265, pointFibre266, pointFibre267, pointFibre268, pointFibre269, pointFibre270, pointFibre271] <;> rfl


end FalsifaiC7.TenSide
