/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled kernel candidate; actual statements and lists retained. -/
import FalsifaiC7.Factors
import FalsifaiC7.Parity

namespace FalsifaiC7.HistogramKernel
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000
set_option linter.constructorNameAsVariable false

/-- Exact executable version of the existing graph-mask predicate. -/
def histogramMask (x : BaseC7.Code) : Mask :=
  ((factorLists 1).any (wconf x),
    (factorLists 2).any (wconf x) || (factorLists 3).any (wconf x))

theorem hitListChecked (xs : List BaseC7.Code) (x : BaseC7.Code) :
    hit G5 xs.toFinset x = xs.any (wconf x) := by
  apply bool_eq_of_iff
  rw [hit_iff, List.any_eq_true]
  constructor
  · rintro ⟨y,hy,hc⟩
    exact ⟨y,List.mem_toFinset.mp hy,(conflict_G5 x y).mp hc⟩
  · rintro ⟨y,hy,hc⟩
    exact ⟨y,List.mem_toFinset.mpr hy,(conflict_G5 x y).mpr hc⟩

theorem histogramMaskGraph (x : BaseC7.Code) :
    graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3) x = histogramMask x := by
  simp only [graphMask, hitUnion, factorSet, hitListChecked, histogramMask]

/-- Preserve the actual Finset profile, using only injectivity and the checked
    nodup of the original factor list. No physical graph enumeration. -/
theorem profileMapList (f : BaseC7.Code → BaseC7.Code) (hf : Function.Injective f)
    (i : Fin 21) (m : Mask) :
    profile ((factorSet i).image f)
      (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3)) m =
    ((factorLists i).filter (fun x => decide (histogramMask (f x) = m))).length := by
  unfold profile bucket
  have he : ((factorSet i).image f).filter
      (fun x => graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3) x = m) =
      (((factorLists i).filter (fun x => decide (histogramMask (f x) = m))).toFinset).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hmask⟩ := Finset.mem_filter.mp hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      change y ∈ (factorLists i).toFinset at hy
      apply Finset.mem_image.mpr
      refine ⟨y, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hy, ?_⟩), rfl⟩
      have hm : histogramMask (f y) = m := (histogramMaskGraph (f y)).symm.trans hmask
      simpa only [decide_eq_true_eq] using hm
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      have hy' := List.mem_filter.mp (List.mem_toFinset.mp hy)
      have hyOrig : y ∈ factorSet i := List.mem_toFinset.mpr hy'.1
      have hm : histogramMask (f y) = m := by
        simpa only [decide_eq_true_eq] using hy'.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,hyOrig,rfl⟩,
        (histogramMaskGraph (f y)).trans hm⟩
  rw [he, Finset.card_image_of_injOn hf.injOn,
    List.toFinset_card_of_nodup ((factorListsNodup i).filter _)]

theorem countMappedMask (xs : List BaseC7.Code) (f : BaseC7.Code → Mask) (m : Mask) :
    (xs.filter (fun x => decide (f x = m))).length =
    ((xs.map f).filter (fun z => decide (z = m))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x = m <;> simp [h, ih]

theorem profileMapViaMasks (f : BaseC7.Code → BaseC7.Code) (hf : Function.Injective f)
    (i : Fin 21) (m : Mask) :
    profile ((factorSet i).image f)
      (graphMask G5 (factorSet 1) (factorSet 2 ∪ factorSet 3)) m =
    (((factorLists i).map (fun x => histogramMask (f x))).filter
      (fun z => decide (z = m))).length :=
  (profileMapList f hf i m).trans (countMappedMask (factorLists i) (fun x => histogramMask (f x)) m)

#print axioms profileMapViaMasks

end FalsifaiC7.HistogramKernel
