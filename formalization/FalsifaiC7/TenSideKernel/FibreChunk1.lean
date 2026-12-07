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

private theorem pointFibre16 : (List.finRange 7).all (fibreOK (2385,2182)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 2385)).all (fun x =>
        ((tList 0).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_2385, fibreFilter_0_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 2385)).all (fun x =>
        ((tList 3).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_2385, fibreFilter_3_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 2385)).all (fun x =>
        ((tList 2).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_2385, fibreFilter_2_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 2385)).all (fun x =>
        ((tList 6).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_2385, fibreFilter_6_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 2385)).all (fun x =>
        ((tList 5).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_2385, fibreFilter_5_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 2385)).all (fun x =>
        ((tList 1).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_2385, fibreFilter_1_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 2385)).all (fun x =>
        ((tList 4).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_2385, fibreFilter_4_2182] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre17 : (List.finRange 7).all (fibreOK (4092,2182)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 4092)).all (fun x =>
        ((tList 0).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_4092, fibreFilter_0_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 4092)).all (fun x =>
        ((tList 3).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_4092, fibreFilter_3_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 4092)).all (fun x =>
        ((tList 2).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_4092, fibreFilter_2_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 4092)).all (fun x =>
        ((tList 6).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_4092, fibreFilter_6_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 4092)).all (fun x =>
        ((tList 5).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_4092, fibreFilter_5_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 4092)).all (fun x =>
        ((tList 1).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_4092, fibreFilter_1_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 4092)).all (fun x =>
        ((tList 4).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_4092, fibreFilter_4_2182] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre18 : (List.finRange 7).all (fibreOK (12277,2182)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 12277)).all (fun x =>
        ((tList 0).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_12277, fibreFilter_0_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 12277)).all (fun x =>
        ((tList 3).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_12277, fibreFilter_3_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 12277)).all (fun x =>
        ((tList 2).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_12277, fibreFilter_2_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 12277)).all (fun x =>
        ((tList 6).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_12277, fibreFilter_6_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 12277)).all (fun x =>
        ((tList 5).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_12277, fibreFilter_5_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 12277)).all (fun x =>
        ((tList 1).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_12277, fibreFilter_1_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 12277)).all (fun x =>
        ((tList 4).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_12277, fibreFilter_4_2182] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre19 : (List.finRange 7).all (fibreOK (13158,2182)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13158)).all (fun x =>
        ((tList 0).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13158, fibreFilter_0_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13158)).all (fun x =>
        ((tList 3).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13158, fibreFilter_3_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13158)).all (fun x =>
        ((tList 2).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13158, fibreFilter_2_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13158)).all (fun x =>
        ((tList 6).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13158, fibreFilter_6_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13158)).all (fun x =>
        ((tList 5).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13158, fibreFilter_5_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13158)).all (fun x =>
        ((tList 1).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13158, fibreFilter_1_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13158)).all (fun x =>
        ((tList 4).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13158, fibreFilter_4_2182] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre20 : (List.finRange 7).all (fibreOK (13364,2182)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13364)).all (fun x =>
        ((tList 0).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13364, fibreFilter_0_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13364)).all (fun x =>
        ((tList 3).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13364, fibreFilter_3_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13364)).all (fun x =>
        ((tList 2).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13364, fibreFilter_2_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13364)).all (fun x =>
        ((tList 6).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13364, fibreFilter_6_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13364)).all (fun x =>
        ((tList 5).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13364, fibreFilter_5_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13364)).all (fun x =>
        ((tList 1).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13364, fibreFilter_1_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13364)).all (fun x =>
        ((tList 4).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13364, fibreFilter_4_2182] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre21 : (List.finRange 7).all (fibreOK (13425,2182)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 13425)).all (fun x =>
        ((tList 0).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_13425, fibreFilter_0_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 13425)).all (fun x =>
        ((tList 3).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_13425, fibreFilter_3_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 13425)).all (fun x =>
        ((tList 2).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_13425, fibreFilter_2_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 13425)).all (fun x =>
        ((tList 6).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_13425, fibreFilter_6_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 13425)).all (fun x =>
        ((tList 5).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_13425, fibreFilter_5_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 13425)).all (fun x =>
        ((tList 1).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_13425, fibreFilter_1_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 13425)).all (fun x =>
        ((tList 4).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_13425, fibreFilter_4_2182] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre22 : (List.finRange 7).all (fibreOK (15685,2182)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 15685)).all (fun x =>
        ((tList 0).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_15685, fibreFilter_0_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 15685)).all (fun x =>
        ((tList 3).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_15685, fibreFilter_3_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 15685)).all (fun x =>
        ((tList 2).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_15685, fibreFilter_2_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 15685)).all (fun x =>
        ((tList 6).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_15685, fibreFilter_6_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 15685)).all (fun x =>
        ((tList 5).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_15685, fibreFilter_5_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 15685)).all (fun x =>
        ((tList 1).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_15685, fibreFilter_1_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 15685)).all (fun x =>
        ((tList 4).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_15685, fibreFilter_4_2182] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre23 : (List.finRange 7).all (fibreOK (16204,2182)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 16204)).all (fun x =>
        ((tList 0).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_16204, fibreFilter_0_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 16204)).all (fun x =>
        ((tList 3).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_16204, fibreFilter_3_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 16204)).all (fun x =>
        ((tList 2).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_16204, fibreFilter_2_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 16204)).all (fun x =>
        ((tList 6).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_16204, fibreFilter_6_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 16204)).all (fun x =>
        ((tList 5).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_16204, fibreFilter_5_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 16204)).all (fun x =>
        ((tList 1).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_16204, fibreFilter_1_2182] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 16204)).all (fun x =>
        ((tList 4).filter (wconf 2182)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_16204, fibreFilter_4_2182] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK2 : addChunk2.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk2
  simp only [List.all_cons, List.all_nil, pointFibre16, pointFibre17, pointFibre18, pointFibre19, pointFibre20, pointFibre21, pointFibre22, pointFibre23] <;> rfl

private theorem pointFibre24 : (List.finRange 7).all (fibreOK (221,2385)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 221)).all (fun x =>
        ((tList 0).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_221, fibreFilter_0_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 221)).all (fun x =>
        ((tList 3).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_221, fibreFilter_3_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 221)).all (fun x =>
        ((tList 2).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_221, fibreFilter_2_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 221)).all (fun x =>
        ((tList 6).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_221, fibreFilter_6_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 221)).all (fun x =>
        ((tList 5).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_221, fibreFilter_5_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 221)).all (fun x =>
        ((tList 1).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_221, fibreFilter_1_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 221)).all (fun x =>
        ((tList 4).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_221, fibreFilter_4_2385] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre25 : (List.finRange 7).all (fibreOK (1825,2385)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 1825)).all (fun x =>
        ((tList 0).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_1825, fibreFilter_0_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 1825)).all (fun x =>
        ((tList 3).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_1825, fibreFilter_3_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 1825)).all (fun x =>
        ((tList 2).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_1825, fibreFilter_2_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 1825)).all (fun x =>
        ((tList 6).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_1825, fibreFilter_6_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 1825)).all (fun x =>
        ((tList 5).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_1825, fibreFilter_5_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 1825)).all (fun x =>
        ((tList 1).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_1825, fibreFilter_1_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 1825)).all (fun x =>
        ((tList 4).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_1825, fibreFilter_4_2385] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre26 : (List.finRange 7).all (fibreOK (3810,2385)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 3810)).all (fun x =>
        ((tList 0).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_3810, fibreFilter_0_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 3810)).all (fun x =>
        ((tList 3).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_3810, fibreFilter_3_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 3810)).all (fun x =>
        ((tList 2).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_3810, fibreFilter_2_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 3810)).all (fun x =>
        ((tList 6).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_3810, fibreFilter_6_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 3810)).all (fun x =>
        ((tList 5).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_3810, fibreFilter_5_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 3810)).all (fun x =>
        ((tList 1).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_3810, fibreFilter_1_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 3810)).all (fun x =>
        ((tList 4).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_3810, fibreFilter_4_2385] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre27 : (List.finRange 7).all (fibreOK (5408,2385)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 5408)).all (fun x =>
        ((tList 0).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_5408, fibreFilter_0_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 5408)).all (fun x =>
        ((tList 3).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_5408, fibreFilter_3_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 5408)).all (fun x =>
        ((tList 2).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_5408, fibreFilter_2_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 5408)).all (fun x =>
        ((tList 6).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_5408, fibreFilter_6_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 5408)).all (fun x =>
        ((tList 5).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_5408, fibreFilter_5_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 5408)).all (fun x =>
        ((tList 1).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_5408, fibreFilter_1_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 5408)).all (fun x =>
        ((tList 4).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_5408, fibreFilter_4_2385] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre28 : (List.finRange 7).all (fibreOK (6110,2385)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6110)).all (fun x =>
        ((tList 0).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6110, fibreFilter_0_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6110)).all (fun x =>
        ((tList 3).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6110, fibreFilter_3_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6110)).all (fun x =>
        ((tList 2).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6110, fibreFilter_2_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6110)).all (fun x =>
        ((tList 6).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6110, fibreFilter_6_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6110)).all (fun x =>
        ((tList 5).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6110, fibreFilter_5_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6110)).all (fun x =>
        ((tList 1).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6110, fibreFilter_1_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6110)).all (fun x =>
        ((tList 4).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6110, fibreFilter_4_2385] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre29 : (List.finRange 7).all (fibreOK (6846,2385)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 6846)).all (fun x =>
        ((tList 0).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_6846, fibreFilter_0_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 6846)).all (fun x =>
        ((tList 3).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_6846, fibreFilter_3_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 6846)).all (fun x =>
        ((tList 2).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_6846, fibreFilter_2_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 6846)).all (fun x =>
        ((tList 6).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_6846, fibreFilter_6_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 6846)).all (fun x =>
        ((tList 5).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_6846, fibreFilter_5_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 6846)).all (fun x =>
        ((tList 1).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_6846, fibreFilter_1_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 6846)).all (fun x =>
        ((tList 4).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_6846, fibreFilter_4_2385] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre30 : (List.finRange 7).all (fibreOK (7525,2385)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 7525)).all (fun x =>
        ((tList 0).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_7525, fibreFilter_0_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 7525)).all (fun x =>
        ((tList 3).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_7525, fibreFilter_3_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 7525)).all (fun x =>
        ((tList 2).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_7525, fibreFilter_2_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 7525)).all (fun x =>
        ((tList 6).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_7525, fibreFilter_6_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 7525)).all (fun x =>
        ((tList 5).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_7525, fibreFilter_5_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 7525)).all (fun x =>
        ((tList 1).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_7525, fibreFilter_1_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 7525)).all (fun x =>
        ((tList 4).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_7525, fibreFilter_4_2385] <;> (try unfold dropsList) <;> decide +kernel
private theorem pointFibre31 : (List.finRange 7).all (fibreOK (9681,2385)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  fin_cases i
  · change ((tList 0).filter (wconf 9681)).all (fun x =>
        ((tList 0).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_0_9681, fibreFilter_0_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 5).filter (wconf 9681)).all (fun x =>
        ((tList 3).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_5_9681, fibreFilter_3_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 6).filter (wconf 9681)).all (fun x =>
        ((tList 2).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_6_9681, fibreFilter_2_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 3).filter (wconf 9681)).all (fun x =>
        ((tList 6).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_3_9681, fibreFilter_6_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 2).filter (wconf 9681)).all (fun x =>
        ((tList 5).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_2_9681, fibreFilter_5_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 4).filter (wconf 9681)).all (fun x =>
        ((tList 1).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_4_9681, fibreFilter_1_2385] <;> (try unfold dropsList) <;> decide +kernel
  · change ((tList 1).filter (wconf 9681)).all (fun x =>
        ((tList 4).filter (wconf 2385)).all (fun y => dropsList.contains (x,y))) = true
    simp only [fibreFilter_1_9681, fibreFilter_4_2385] <;> (try unfold dropsList) <;> decide +kernel

theorem fibreChunkOK3 : addChunk3.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  unfold addChunk3
  simp only [List.all_cons, List.all_nil, pointFibre24, pointFibre25, pointFibre26, pointFibre27, pointFibre28, pointFibre29, pointFibre30, pointFibre31] <;> rfl


end FalsifaiC7.TenSide
