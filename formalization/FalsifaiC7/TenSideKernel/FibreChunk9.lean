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

private theorem pointFibre144 : (List.finRange 7).all (fibreOK (6494,12844)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6494)).all (fun x =>
        ((tList 0).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6494, fibreFilter_0_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6494)).all (fun x =>
        ((tList 3).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6494, fibreFilter_3_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6494)).all (fun x =>
        ((tList 2).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6494, fibreFilter_2_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6494)).all (fun x =>
        ((tList 6).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6494, fibreFilter_6_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6494)).all (fun x =>
        ((tList 5).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6494, fibreFilter_5_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6494)).all (fun x =>
        ((tList 1).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6494, fibreFilter_1_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6494)).all (fun x =>
        ((tList 4).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6494, fibreFilter_4_12844] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre145 : (List.finRange 7).all (fibreOK (10219,12844)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10219)).all (fun x =>
        ((tList 0).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10219, fibreFilter_0_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10219)).all (fun x =>
        ((tList 3).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10219, fibreFilter_3_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10219)).all (fun x =>
        ((tList 2).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10219, fibreFilter_2_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10219)).all (fun x =>
        ((tList 6).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10219, fibreFilter_6_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10219)).all (fun x =>
        ((tList 5).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10219, fibreFilter_5_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10219)).all (fun x =>
        ((tList 1).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10219, fibreFilter_1_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10219)).all (fun x =>
        ((tList 4).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10219, fibreFilter_4_12844] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre146 : (List.finRange 7).all (fibreOK (12864,12844)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12864)).all (fun x =>
        ((tList 0).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12864, fibreFilter_0_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12864)).all (fun x =>
        ((tList 3).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12864, fibreFilter_3_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12864)).all (fun x =>
        ((tList 2).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12864, fibreFilter_2_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12864)).all (fun x =>
        ((tList 6).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12864, fibreFilter_6_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12864)).all (fun x =>
        ((tList 5).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12864, fibreFilter_5_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12864)).all (fun x =>
        ((tList 1).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12864, fibreFilter_1_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12864)).all (fun x =>
        ((tList 4).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12864, fibreFilter_4_12844] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre147 : (List.finRange 7).all (fibreOK (13358,12844)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13358)).all (fun x =>
        ((tList 0).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13358, fibreFilter_0_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13358)).all (fun x =>
        ((tList 3).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13358, fibreFilter_3_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13358)).all (fun x =>
        ((tList 2).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13358, fibreFilter_2_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13358)).all (fun x =>
        ((tList 6).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13358, fibreFilter_6_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13358)).all (fun x =>
        ((tList 5).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13358, fibreFilter_5_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13358)).all (fun x =>
        ((tList 1).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13358, fibreFilter_1_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13358)).all (fun x =>
        ((tList 4).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13358, fibreFilter_4_12844] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre148 : (List.finRange 7).all (fibreOK (13677,12844)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13677)).all (fun x =>
        ((tList 0).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13677, fibreFilter_0_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13677)).all (fun x =>
        ((tList 3).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13677, fibreFilter_3_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13677)).all (fun x =>
        ((tList 2).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13677, fibreFilter_2_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13677)).all (fun x =>
        ((tList 6).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13677, fibreFilter_6_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13677)).all (fun x =>
        ((tList 5).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13677, fibreFilter_5_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13677)).all (fun x =>
        ((tList 1).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13677, fibreFilter_1_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13677)).all (fun x =>
        ((tList 4).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13677, fibreFilter_4_12844] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre149 : (List.finRange 7).all (fibreOK (14733,12844)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 14733)).all (fun x =>
        ((tList 0).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_14733, fibreFilter_0_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 14733)).all (fun x =>
        ((tList 3).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_14733, fibreFilter_3_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 14733)).all (fun x =>
        ((tList 2).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_14733, fibreFilter_2_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 14733)).all (fun x =>
        ((tList 6).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_14733, fibreFilter_6_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 14733)).all (fun x =>
        ((tList 5).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_14733, fibreFilter_5_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 14733)).all (fun x =>
        ((tList 1).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_14733, fibreFilter_1_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 14733)).all (fun x =>
        ((tList 4).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_14733, fibreFilter_4_12844] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre150 : (List.finRange 7).all (fibreOK (15643,12844)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15643)).all (fun x =>
        ((tList 0).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15643, fibreFilter_0_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15643)).all (fun x =>
        ((tList 3).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15643, fibreFilter_3_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15643)).all (fun x =>
        ((tList 2).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15643, fibreFilter_2_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15643)).all (fun x =>
        ((tList 6).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15643, fibreFilter_6_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15643)).all (fun x =>
        ((tList 5).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15643, fibreFilter_5_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15643)).all (fun x =>
        ((tList 1).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15643, fibreFilter_1_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15643)).all (fun x =>
        ((tList 4).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15643, fibreFilter_4_12844] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre151 : (List.finRange 7).all (fibreOK (15910,12844)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15910)).all (fun x =>
        ((tList 0).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15910, fibreFilter_0_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15910)).all (fun x =>
        ((tList 3).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15910, fibreFilter_3_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15910)).all (fun x =>
        ((tList 2).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15910, fibreFilter_2_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15910)).all (fun x =>
        ((tList 6).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15910, fibreFilter_6_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15910)).all (fun x =>
        ((tList 5).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15910, fibreFilter_5_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15910)).all (fun x =>
        ((tList 1).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15910, fibreFilter_1_12844] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15910)).all (fun x =>
        ((tList 4).filter (wconf 12844)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15910, fibreFilter_4_12844] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK18 : addChunk18.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk18
  simp only [List.all_cons, List.all_nil, pointFibre144, pointFibre145, pointFibre146, pointFibre147, pointFibre148, pointFibre149, pointFibre150, pointFibre151] <;> rfl

private theorem pointFibre152 : (List.finRange 7).all (fibreOK (221,12864)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 221)).all (fun x =>
        ((tList 0).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_221, fibreFilter_0_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 221)).all (fun x =>
        ((tList 3).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_221, fibreFilter_3_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 221)).all (fun x =>
        ((tList 2).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_221, fibreFilter_2_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 221)).all (fun x =>
        ((tList 6).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_221, fibreFilter_6_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 221)).all (fun x =>
        ((tList 5).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_221, fibreFilter_5_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 221)).all (fun x =>
        ((tList 1).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_221, fibreFilter_1_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 221)).all (fun x =>
        ((tList 4).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_221, fibreFilter_4_12864] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre153 : (List.finRange 7).all (fibreOK (1825,12864)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 1825)).all (fun x =>
        ((tList 0).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_1825, fibreFilter_0_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 1825)).all (fun x =>
        ((tList 3).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_1825, fibreFilter_3_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 1825)).all (fun x =>
        ((tList 2).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_1825, fibreFilter_2_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 1825)).all (fun x =>
        ((tList 6).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_1825, fibreFilter_6_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 1825)).all (fun x =>
        ((tList 5).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_1825, fibreFilter_5_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 1825)).all (fun x =>
        ((tList 1).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_1825, fibreFilter_1_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 1825)).all (fun x =>
        ((tList 4).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_1825, fibreFilter_4_12864] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre154 : (List.finRange 7).all (fibreOK (2182,12864)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2182)).all (fun x =>
        ((tList 0).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2182, fibreFilter_0_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2182)).all (fun x =>
        ((tList 3).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2182, fibreFilter_3_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2182)).all (fun x =>
        ((tList 2).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2182, fibreFilter_2_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2182)).all (fun x =>
        ((tList 6).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2182, fibreFilter_6_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2182)).all (fun x =>
        ((tList 5).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2182, fibreFilter_5_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2182)).all (fun x =>
        ((tList 1).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2182, fibreFilter_1_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2182)).all (fun x =>
        ((tList 4).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2182, fibreFilter_4_12864] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre155 : (List.finRange 7).all (fibreOK (3810,12864)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 3810)).all (fun x =>
        ((tList 0).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_3810, fibreFilter_0_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 3810)).all (fun x =>
        ((tList 3).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_3810, fibreFilter_3_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 3810)).all (fun x =>
        ((tList 2).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_3810, fibreFilter_2_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 3810)).all (fun x =>
        ((tList 6).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_3810, fibreFilter_6_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 3810)).all (fun x =>
        ((tList 5).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_3810, fibreFilter_5_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 3810)).all (fun x =>
        ((tList 1).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_3810, fibreFilter_1_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 3810)).all (fun x =>
        ((tList 4).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_3810, fibreFilter_4_12864] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre156 : (List.finRange 7).all (fibreOK (5408,12864)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 5408)).all (fun x =>
        ((tList 0).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_5408, fibreFilter_0_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 5408)).all (fun x =>
        ((tList 3).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_5408, fibreFilter_3_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 5408)).all (fun x =>
        ((tList 2).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_5408, fibreFilter_2_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 5408)).all (fun x =>
        ((tList 6).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_5408, fibreFilter_6_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 5408)).all (fun x =>
        ((tList 5).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_5408, fibreFilter_5_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 5408)).all (fun x =>
        ((tList 1).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_5408, fibreFilter_1_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 5408)).all (fun x =>
        ((tList 4).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_5408, fibreFilter_4_12864] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre157 : (List.finRange 7).all (fibreOK (6093,12864)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6093)).all (fun x =>
        ((tList 0).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6093, fibreFilter_0_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6093)).all (fun x =>
        ((tList 3).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6093, fibreFilter_3_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6093)).all (fun x =>
        ((tList 2).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6093, fibreFilter_2_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6093)).all (fun x =>
        ((tList 6).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6093, fibreFilter_6_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6093)).all (fun x =>
        ((tList 5).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6093, fibreFilter_5_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6093)).all (fun x =>
        ((tList 1).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6093, fibreFilter_1_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6093)).all (fun x =>
        ((tList 4).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6093, fibreFilter_4_12864] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre158 : (List.finRange 7).all (fibreOK (6846,12864)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6846)).all (fun x =>
        ((tList 0).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6846, fibreFilter_0_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6846)).all (fun x =>
        ((tList 3).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6846, fibreFilter_3_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6846)).all (fun x =>
        ((tList 2).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6846, fibreFilter_2_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6846)).all (fun x =>
        ((tList 6).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6846, fibreFilter_6_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6846)).all (fun x =>
        ((tList 5).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6846, fibreFilter_5_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6846)).all (fun x =>
        ((tList 1).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6846, fibreFilter_1_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6846)).all (fun x =>
        ((tList 4).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6846, fibreFilter_4_12864] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre159 : (List.finRange 7).all (fibreOK (9681,12864)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 9681)).all (fun x =>
        ((tList 0).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_9681, fibreFilter_0_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 9681)).all (fun x =>
        ((tList 3).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_9681, fibreFilter_3_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 9681)).all (fun x =>
        ((tList 2).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_9681, fibreFilter_2_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 9681)).all (fun x =>
        ((tList 6).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_9681, fibreFilter_6_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 9681)).all (fun x =>
        ((tList 5).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_9681, fibreFilter_5_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 9681)).all (fun x =>
        ((tList 1).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_9681, fibreFilter_1_12864] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 9681)).all (fun x =>
        ((tList 4).filter (wconf 12864)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_9681, fibreFilter_4_12864] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK19 : addChunk19.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk19
  simp only [List.all_cons, List.all_nil, pointFibre152, pointFibre153, pointFibre154, pointFibre155, pointFibre156, pointFibre157, pointFibre158, pointFibre159] <;> rfl


end FalsifaiC7.TenSide
