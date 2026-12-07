/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled integrated exchange candidate. -/
import FalsifaiC7.TenSideAvoidCore

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

-- Avoid normalization of huge concrete sets by a style-only linter.
set_option linter.constructorNameAsVariable false

/-- Abstract list membership, not finite search over the entire graph. -/
theorem hitList (xs : List BaseC7.Code) (x : BaseC7.Code) :
    hit G5 xs.toFinset x = xs.any (wconf x) := by
  apply bool_eq_of_iff
  rw [hit_iff, List.any_eq_true]
  constructor
  · rintro ⟨y,hy,hc⟩
    exact ⟨y,List.mem_toFinset.mp hy,(conflict_G5 x y).mp hc⟩
  · rintro ⟨y,hy,hc⟩
    exact ⟨y,List.mem_toFinset.mpr hy,(conflict_G5 x y).mpr hc⟩

def listMask (x : BaseC7.Code) : Mask :=
  ((factorLists 1).any (wconf x),
    (factorLists 2).any (wconf x) || (factorLists 3).any (wconf x))

theorem graphMask_list (x : BaseC7.Code) :
    graphMask G5 evenBase oddBase x = listMask x := by
  simp only [graphMask, evenBase, oddBase, hitUnion, factorSet, hitList, listMask]

def listAvoidPair (p : Point) : Bool :=
  !(((listMask p.1).1 && (listMask p.2).1) ||
    ((listMask p.1).2 && (listMask p.2).2))

theorem avoidPair_list (p : Point) : avoidPair p = listAvoidPair p := by
  simp only [avoidPair, listAvoidPair, evenBase, oddBase, hitUnion, factorSet, hitList, listMask]

theorem farListCard (xs : List Point) (h : xs.Nodup) :
    (far G10 xs.toFinset evenPair).card = (xs.filter listAvoidPair).length := by
  rw [farPair]
  have he : xs.toFinset.filter (fun p => avoidPair p = true) =
      (xs.filter listAvoidPair).toFinset := by
    ext p
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, avoidPair_list]
  rw [he, List.toFinset_card_of_nodup (h.filter _)]

theorem exchangeCountFlags {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = ((xs.map p).filter id).length := by
  simp only [List.filter_map, List.length_map, Function.comp_def, id_eq]


theorem mask_172 : listMask 172 = (true,false) := by decide +kernel

theorem mask_221 : listMask 221 = (true,false) := by decide +kernel

theorem mask_1409 : listMask 1409 = (true,false) := by decide +kernel

theorem mask_1825 : listMask 1825 = (true,false) := by decide +kernel

theorem mask_1832 : listMask 1832 = (true,false) := by decide +kernel

theorem mask_2182 : listMask 2182 = (true,true) := by decide +kernel

theorem mask_2385 : listMask 2385 = (false,true) := by decide +kernel

theorem mask_2671 : listMask 2671 = (true,true) := by decide +kernel

theorem mask_3660 : listMask 3660 = (true,true) := by decide +kernel

theorem mask_3810 : listMask 3810 = (true,false) := by decide +kernel

theorem mask_4092 : listMask 4092 = (true,false) := by decide +kernel

theorem mask_5408 : listMask 5408 = (true,false) := by decide +kernel

theorem mask_5751 : listMask 5751 = (true,false) := by decide +kernel

theorem mask_6093 : listMask 6093 = (true,false) := by decide +kernel

theorem mask_6110 : listMask 6110 = (false,true) := by decide +kernel

theorem mask_6494 : listMask 6494 = (true,false) := by decide +kernel

theorem mask_6504 : listMask 6504 = (true,true) := by decide +kernel

theorem mask_6846 : listMask 6846 = (true,false) := by decide +kernel

theorem mask_7189 : listMask 7189 = (true,false) := by decide +kernel

theorem mask_7525 : listMask 7525 = (true,true) := by decide +kernel

theorem mask_8444 : listMask 8444 = (true,false) := by decide +kernel

theorem mask_9632 : listMask 9632 = (true,false) := by decide +kernel

theorem mask_9681 : listMask 9681 = (true,false) := by decide +kernel

theorem mask_10079 : listMask 10079 = (true,true) := by decide +kernel

theorem mask_10219 : listMask 10219 = (false,true) := by decide +kernel

theorem mask_10429 : listMask 10429 = (true,false) := by decide +kernel

theorem mask_10436 : listMask 10436 = (true,false) := by decide +kernel

theorem mask_10845 : listMask 10845 = (true,false) := by decide +kernel

theorem mask_12277 : listMask 12277 = (false,true) := by decide +kernel

theorem mask_12844 : listMask 12844 = (true,false) := by decide +kernel

theorem mask_12864 : listMask 12864 = (false,true) := by decide +kernel

theorem mask_12887 : listMask 12887 = (true,false) := by decide +kernel

theorem mask_12888 : listMask 12888 = (true,false) := by decide +kernel

theorem mask_13158 : listMask 13158 = (false,true) := by decide +kernel

theorem mask_13239 : listMask 13239 = (true,true) := by decide +kernel

theorem mask_13358 : listMask 13358 = (false,true) := by decide +kernel

theorem mask_13364 : listMask 13364 = (false,true) := by decide +kernel

theorem mask_13425 : listMask 13425 = (false,true) := by decide +kernel

theorem mask_13677 : listMask 13677 = (false,true) := by decide +kernel

theorem mask_14733 : listMask 14733 = (false,true) := by decide +kernel

theorem mask_15643 : listMask 15643 = (true,false) := by decide +kernel

theorem mask_15685 : listMask 15685 = (true,false) := by decide +kernel

theorem mask_15822 : listMask 15822 = (true,true) := by decide +kernel

theorem mask_15910 : listMask 15910 = (false,true) := by decide +kernel

theorem mask_16046 : listMask 16046 = (false,true) := by decide +kernel

theorem mask_16124 : listMask 16124 = (true,false) := by decide +kernel

theorem mask_16125 : listMask 16125 = (true,false) := by decide +kernel

theorem mask_16175 : listMask 16175 = (true,true) := by decide +kernel

theorem mask_16204 : listMask 16204 = (false,true) := by decide +kernel

theorem mask_16388 : listMask 16388 = (true,true) := by decide +kernel

end FalsifaiC7.TenSide
