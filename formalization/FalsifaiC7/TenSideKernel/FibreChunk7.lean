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

private theorem pointFibre112 : (List.finRange 7).all (fibreOK (1825,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 1825)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_1825, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 1825)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_1825, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 1825)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_1825, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 1825)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_1825, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 1825)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_1825, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 1825)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_1825, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 1825)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_1825, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre113 : (List.finRange 7).all (fibreOK (2182,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2182)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2182, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2182)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2182, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2182)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2182, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2182)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2182, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2182)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2182, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2182)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2182, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2182)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2182, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre114 : (List.finRange 7).all (fibreOK (3810,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 3810)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_3810, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 3810)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_3810, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 3810)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_3810, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 3810)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_3810, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 3810)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_3810, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 3810)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_3810, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 3810)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_3810, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre115 : (List.finRange 7).all (fibreOK (5408,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 5408)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_5408, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 5408)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_5408, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 5408)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_5408, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 5408)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_5408, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 5408)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_5408, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 5408)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_5408, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 5408)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_5408, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre116 : (List.finRange 7).all (fibreOK (6093,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6093)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6093, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6093)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6093, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6093)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6093, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6093)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6093, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6093)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6093, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6093)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6093, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6093)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6093, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre117 : (List.finRange 7).all (fibreOK (6846,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6846)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6846, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6846)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6846, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6846)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6846, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6846)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6846, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6846)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6846, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6846)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6846, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6846)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6846, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre118 : (List.finRange 7).all (fibreOK (9681,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 9681)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_9681, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 9681)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_9681, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 9681)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_9681, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 9681)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_9681, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 9681)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_9681, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 9681)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_9681, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 9681)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_9681, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre119 : (List.finRange 7).all (fibreOK (10429,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10429)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10429, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10429)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10429, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10429)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10429, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10429)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10429, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10429)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10429, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10429)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10429, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10429)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10429, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK14 : addChunk14.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk14
  simp only [List.all_cons, List.all_nil, pointFibre112, pointFibre113, pointFibre114, pointFibre115, pointFibre116, pointFibre117, pointFibre118, pointFibre119] <;> rfl

private theorem pointFibre120 : (List.finRange 7).all (fibreOK (10845,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10845)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10845, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10845)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10845, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10845)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10845, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10845)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10845, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10845)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10845, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10845)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10845, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10845)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10845, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre121 : (List.finRange 7).all (fibreOK (12888,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12888)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12888, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12888)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12888, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12888)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12888, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12888)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12888, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12888)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12888, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12888)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12888, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12888)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12888, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre122 : (List.finRange 7).all (fibreOK (15822,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15822)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15822, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15822)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15822, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15822)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15822, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15822)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15822, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15822)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15822, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15822)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15822, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15822)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15822, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre123 : (List.finRange 7).all (fibreOK (16125,10219)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16125)).all (fun x =>
        ((tList 0).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16125, fibreFilter_0_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16125)).all (fun x =>
        ((tList 3).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16125, fibreFilter_3_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16125)).all (fun x =>
        ((tList 2).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16125, fibreFilter_2_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16125)).all (fun x =>
        ((tList 6).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16125, fibreFilter_6_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16125)).all (fun x =>
        ((tList 5).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16125, fibreFilter_5_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16125)).all (fun x =>
        ((tList 1).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16125, fibreFilter_1_10219] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16125)).all (fun x =>
        ((tList 4).filter (wconf 10219)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16125, fibreFilter_4_10219] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre124 : (List.finRange 7).all (fibreOK (2385,10429)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_10429] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre125 : (List.finRange 7).all (fibreOK (6494,10429)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_10429] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre126 : (List.finRange 7).all (fibreOK (10219,10429)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_10429] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre127 : (List.finRange 7).all (fibreOK (12864,10429)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_10429] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 10429)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_10429] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK15 : addChunk15.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk15
  simp only [List.all_cons, List.all_nil, pointFibre120, pointFibre121, pointFibre122, pointFibre123, pointFibre124, pointFibre125, pointFibre126, pointFibre127] <;> rfl


end FalsifaiC7.TenSide
