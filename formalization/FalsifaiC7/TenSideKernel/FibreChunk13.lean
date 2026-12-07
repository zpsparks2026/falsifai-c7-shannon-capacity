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

private theorem pointFibre208 : (List.finRange 7).all (fibreOK (2182,13677)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2182)).all (fun x =>
        ((tList 0).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2182, fibreFilter_0_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2182)).all (fun x =>
        ((tList 3).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2182, fibreFilter_3_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2182)).all (fun x =>
        ((tList 2).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2182, fibreFilter_2_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2182)).all (fun x =>
        ((tList 6).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2182, fibreFilter_6_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2182)).all (fun x =>
        ((tList 5).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2182, fibreFilter_5_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2182)).all (fun x =>
        ((tList 1).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2182, fibreFilter_1_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2182)).all (fun x =>
        ((tList 4).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2182, fibreFilter_4_13677] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre209 : (List.finRange 7).all (fibreOK (6093,13677)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6093)).all (fun x =>
        ((tList 0).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6093, fibreFilter_0_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6093)).all (fun x =>
        ((tList 3).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6093, fibreFilter_3_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6093)).all (fun x =>
        ((tList 2).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6093, fibreFilter_2_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6093)).all (fun x =>
        ((tList 6).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6093, fibreFilter_6_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6093)).all (fun x =>
        ((tList 5).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6093, fibreFilter_5_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6093)).all (fun x =>
        ((tList 1).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6093, fibreFilter_1_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6093)).all (fun x =>
        ((tList 4).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6093, fibreFilter_4_13677] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre210 : (List.finRange 7).all (fibreOK (15822,13677)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15822)).all (fun x =>
        ((tList 0).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15822, fibreFilter_0_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15822)).all (fun x =>
        ((tList 3).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15822, fibreFilter_3_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15822)).all (fun x =>
        ((tList 2).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15822, fibreFilter_2_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15822)).all (fun x =>
        ((tList 6).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15822, fibreFilter_6_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15822)).all (fun x =>
        ((tList 5).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15822, fibreFilter_5_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15822)).all (fun x =>
        ((tList 1).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15822, fibreFilter_1_13677] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15822)).all (fun x =>
        ((tList 4).filter (wconf 13677)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15822, fibreFilter_4_13677] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre211 : (List.finRange 7).all (fibreOK (2182,14733)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2182)).all (fun x =>
        ((tList 0).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2182, fibreFilter_0_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2182)).all (fun x =>
        ((tList 3).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2182, fibreFilter_3_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2182)).all (fun x =>
        ((tList 2).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2182, fibreFilter_2_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2182)).all (fun x =>
        ((tList 6).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2182, fibreFilter_6_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2182)).all (fun x =>
        ((tList 5).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2182, fibreFilter_5_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2182)).all (fun x =>
        ((tList 1).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2182, fibreFilter_1_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2182)).all (fun x =>
        ((tList 4).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2182, fibreFilter_4_14733] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre212 : (List.finRange 7).all (fibreOK (6093,14733)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6093)).all (fun x =>
        ((tList 0).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6093, fibreFilter_0_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6093)).all (fun x =>
        ((tList 3).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6093, fibreFilter_3_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6093)).all (fun x =>
        ((tList 2).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6093, fibreFilter_2_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6093)).all (fun x =>
        ((tList 6).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6093, fibreFilter_6_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6093)).all (fun x =>
        ((tList 5).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6093, fibreFilter_5_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6093)).all (fun x =>
        ((tList 1).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6093, fibreFilter_1_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6093)).all (fun x =>
        ((tList 4).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6093, fibreFilter_4_14733] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre213 : (List.finRange 7).all (fibreOK (15822,14733)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15822)).all (fun x =>
        ((tList 0).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15822, fibreFilter_0_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15822)).all (fun x =>
        ((tList 3).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15822, fibreFilter_3_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15822)).all (fun x =>
        ((tList 2).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15822, fibreFilter_2_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15822)).all (fun x =>
        ((tList 6).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15822, fibreFilter_6_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15822)).all (fun x =>
        ((tList 5).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15822, fibreFilter_5_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15822)).all (fun x =>
        ((tList 1).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15822, fibreFilter_1_14733] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15822)).all (fun x =>
        ((tList 4).filter (wconf 14733)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15822, fibreFilter_4_14733] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre214 : (List.finRange 7).all (fibreOK (221,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 221)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_221, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 221)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_221, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 221)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_221, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 221)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_221, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 221)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_221, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 221)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_221, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 221)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_221, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre215 : (List.finRange 7).all (fibreOK (1825,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 1825)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_1825, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 1825)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_1825, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 1825)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_1825, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 1825)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_1825, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 1825)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_1825, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 1825)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_1825, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 1825)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_1825, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK26 : addChunk26.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk26
  simp only [List.all_cons, List.all_nil, pointFibre208, pointFibre209, pointFibre210, pointFibre211, pointFibre212, pointFibre213, pointFibre214, pointFibre215] <;> rfl

private theorem pointFibre216 : (List.finRange 7).all (fibreOK (2182,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2182)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2182, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2182)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2182, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2182)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2182, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2182)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2182, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2182)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2182, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2182)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2182, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2182)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2182, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre217 : (List.finRange 7).all (fibreOK (3810,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 3810)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_3810, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 3810)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_3810, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 3810)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_3810, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 3810)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_3810, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 3810)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_3810, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 3810)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_3810, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 3810)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_3810, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre218 : (List.finRange 7).all (fibreOK (5408,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 5408)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_5408, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 5408)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_5408, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 5408)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_5408, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 5408)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_5408, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 5408)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_5408, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 5408)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_5408, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 5408)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_5408, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre219 : (List.finRange 7).all (fibreOK (6093,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6093)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6093, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6093)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6093, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6093)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6093, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6093)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6093, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6093)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6093, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6093)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6093, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6093)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6093, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre220 : (List.finRange 7).all (fibreOK (6846,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6846)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6846, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6846)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6846, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6846)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6846, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6846)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6846, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6846)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6846, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6846)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6846, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6846)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6846, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre221 : (List.finRange 7).all (fibreOK (10845,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 10845)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_10845, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 10845)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_10845, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 10845)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_10845, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 10845)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_10845, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 10845)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_10845, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 10845)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_10845, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 10845)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_10845, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre222 : (List.finRange 7).all (fibreOK (12888,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12888)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12888, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12888)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12888, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12888)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12888, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12888)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12888, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12888)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12888, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12888)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12888, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12888)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12888, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre223 : (List.finRange 7).all (fibreOK (15822,15643)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15822)).all (fun x =>
        ((tList 0).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15822, fibreFilter_0_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15822)).all (fun x =>
        ((tList 3).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15822, fibreFilter_3_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15822)).all (fun x =>
        ((tList 2).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15822, fibreFilter_2_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15822)).all (fun x =>
        ((tList 6).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15822, fibreFilter_6_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15822)).all (fun x =>
        ((tList 5).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15822, fibreFilter_5_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15822)).all (fun x =>
        ((tList 1).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15822, fibreFilter_1_15643] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15822)).all (fun x =>
        ((tList 4).filter (wconf 15643)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15822, fibreFilter_4_15643] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK27 : addChunk27.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk27
  simp only [List.all_cons, List.all_nil, pointFibre216, pointFibre217, pointFibre218, pointFibre219, pointFibre220, pointFibre221, pointFibre222, pointFibre223] <;> rfl


end FalsifaiC7.TenSide
