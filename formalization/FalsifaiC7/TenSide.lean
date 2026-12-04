/- Copyright (c) 2026 Zach Sparks (falsIF.ai). New proof code MIT.
   The 272+272 exchange data are unchanged from Inan via LVfa, CC BY 4.0;
   see ATTRIBUTION.md and upstream notices. Source exchange blob:
   539e8a257e3bb5a2023aabde8826671778e9074d.
   Verifies the actual ten-dimensional side without expanding an
   all-pairs check over its 134753 physical points. -/
import FalsifaiC7.PhysicalParity
import FalsifaiC7.MixedProduct
import Mathlib.Tactic

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

abbrev Point := BaseC7.Code × BaseC7.Code
abbrev G10 := strongProd G5 G5

/-- T(a,b,c,d,e) = (2-b,d,a,2-c,e) mod 7. -/
def tau (x : BaseC7.Code) : BaseC7.Code :=
  ⟨(((9-dgt 7 x)%7) + 7*dgt 343 x + 49*dgt 1 x +
      343*((9-dgt 49 x)%7) + 2401*dgt 2401 x)%16807, Nat.mod_lt _ (by decide)⟩

def untau (x : BaseC7.Code) : BaseC7.Code :=
  ⟨(dgt 49 x + 7*((9-dgt 1 x)%7) + 49*((9-dgt 343 x)%7) +
      343*dgt 7 x + 2401*dgt 2401 x)%16807, Nat.mod_lt _ (by decide)⟩

theorem tauInverse : ∀ x : BaseC7.Code, untau (tau x) = x := by native_decide

theorem tauInjective : Function.Injective tau := by
  intro x y h
  have hh := congrArg untau h
  simpa only [tauInverse] using hh

theorem tauDigits : ∀ x : BaseC7.Code,
    dgt 1 (tau x) = (9-dgt 7 x)%7 ∧
    dgt 7 (tau x) = dgt 343 x ∧
    dgt 49 (tau x) = dgt 1 x ∧
    dgt 343 (tau x) = (9-dgt 49 x)%7 ∧
    dgt 2401 (tau x) = dgt 2401 x := by native_decide

theorem tauConf (x y : BaseC7.Code) : wconf (tau x) (tau y) = wconf x y := by
  have hx := tauDigits x
  have hy := tauDigits y
  unfold wconf
  rw [hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2,
      hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,hy.2.2.2.2]
  rw [reflectNat _ _ (dgt_lt 7 x) (dgt_lt 7 y),
      reflectNat _ _ (dgt_lt 49 x) (dgt_lt 49 y)]
  ac_rfl

def tSet (i : Fin 21) : Finset BaseC7.Code := (factorSet i).image tau

def tList (i : Fin 21) : List BaseC7.Code := (factorLists i).map tau

theorem memTList (i : Fin 21) (x : BaseC7.Code) :
    x ∈ tList i ↔ x ∈ tSet i := by simp [tList,tSet,factorSet]

theorem tSize (i : Fin 21) : (tSet i).card = expectedSizes i := by
  rw [tSet,Finset.card_image_of_injOn tauInjective.injOn,allSizes]

theorem tIndependent (i : Fin 21) : G5.IsIndepSet ↑(tSet i) := by
  intro x hx y hy hn ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact factorIndependent i hu hv (fun he => hn (congrArg tau he))
    ⟨fun he => hn (congrArg tau he), by simpa only [tauConf] using ha.2⟩

theorem tSep (i j : Fin 21) (h : separation i j = true) : Sep G5 (tSet i) (tSet j) := by
  intro x hx y hy hc
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  apply crossSound i j h u hu v hv
  apply (conflict_G5 u v).mpr
  simpa only [tauConf] using (conflict_G5 (tau u) (tau v)).mp hc

/-- Main code of the ordinary length-ten gadget: the B and O rectangles. -/
def rectLabels : Fin 7 → Fin 21 × Fin 21 :=
  ![(0,0),(5,3),(6,2),(3,6),(2,5),(4,1),(1,4)]

def rect (i : Fin 7) : Finset Point :=
  tSet (rectLabels i).1 ×ˢ tSet (rectLabels i).2

def core : Finset Point := Finset.univ.biUnion rect

theorem rectLabelSep : ∀ i j : Fin 7, i ≠ j →
    (separation (rectLabels i).1 (rectLabels j).1 ||
      separation (rectLabels i).2 (rectLabels j).2) = true := by native_decide

theorem rectSep (i j : Fin 7) (h : i ≠ j) : Sep G10 (rect i) (rect j) := by
  apply FalsifaiC7.Mixed.rectSeparated
  have hh := rectLabelSep i j h
  simp only [Bool.or_eq_true] at hh
  rcases hh with h₁ | h₂
  · exact Or.inl (tSep _ _ h₁)
  · exact Or.inr (tSep _ _ h₂)

theorem rectDisjoint (i j : Fin 7) (h : i ≠ j) : Disjoint (rect i) (rect j) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact rectSep i j h p hp p hq (Or.inl rfl)

theorem coreIndependent : G10.IsIndepSet ↑core := by
  intro x hx y hy hn ha
  obtain ⟨i,_,hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j,_,hyj⟩ := Finset.mem_biUnion.mp hy
  by_cases h : i = j
  · subst j
    exact FalsifaiC7.Mixed.rectIndependent (tIndependent (rectLabels i).1)
      (tIndependent (rectLabels i).2) hxi hyj hn ha
  · exact rectSep i j h x hxi y hyj (Or.inr ha)

theorem coreCard : core.card = 134753 := by
  rw [core,Finset.card_biUnion (fun i _ j _ h => rectDisjoint i j h)]
  have h : (∑ i : Fin 7, (rect i).card) =
      ∑ i : Fin 7, expectedSizes (rectLabels i).1 * expectedSizes (rectLabels i).2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [rect,Finset.card_product,tSize]
  rw [h]
  native_decide

def dropsList : List Point := [
    (2385,172), (6494,172), (10219,172), (12864,172), (13358,172), (13425,172), (15643,172), (16204,172), 
    (2385,1409), (6494,1409), (10219,1409), (12864,1409), (13358,1409), (13425,1409), (15643,1409), (16204,1409), 
    (2385,1832), (6494,1832), (10219,1832), (12864,1832), (13358,1832), (13425,1832), (15643,1832), (16204,1832), 
    (172,2385), (1409,2385), (1832,2385), (3660,2385), (5751,2385), (6504,2385), (7189,2385), (8444,2385), 
    (9632,2385), (10079,2385), (10436,2385), (12887,2385), (13239,2385), (16124,2385), (16388,2385), (2385,2671), 
    (4092,2671), (12277,2671), (13158,2671), (13364,2671), (13425,2671), (15685,2671), (16204,2671), (2385,3660), 
    (6494,3660), (10219,3660), (12864,3660), (13358,3660), (13425,3660), (15643,3660), (16204,3660), (10079,4092), 
    (2385,5751), (6494,5751), (10219,5751), (12864,5751), (13358,5751), (13425,5751), (15643,5751), (16204,5751), 
    (172,6494), (1409,6494), (1832,6494), (2671,6494), (3660,6494), (5751,6494), (6504,6494), (7189,6494), 
    (8444,6494), (9632,6494), (10436,6494), (12887,6494), (13239,6494), (16124,6494), (16175,6494), (16388,6494), 
    (2385,6504), (6494,6504), (10219,6504), (12864,6504), (13358,6504), (13425,6504), (15643,6504), (16204,6504), 
    (2385,7189), (6494,7189), (10219,7189), (12864,7189), (13358,7189), (13425,7189), (15643,7189), (16204,7189), 
    (2385,8444), (6494,8444), (10219,8444), (12864,8444), (13358,8444), (13425,8444), (15643,8444), (16204,8444), 
    (2385,9632), (6494,9632), (10219,9632), (12864,9632), (13358,9632), (13425,9632), (15643,9632), (16204,9632), 
    (6494,10079), (10219,10079), (12864,10079), (13358,10079), (13677,10079), (14733,10079), (15643,10079), (15910,10079), 
    (172,10219), (1409,10219), (1832,10219), (2671,10219), (3660,10219), (5751,10219), (6504,10219), (7189,10219), 
    (8444,10219), (9632,10219), (10436,10219), (12887,10219), (13239,10219), (16124,10219), (16175,10219), (16388,10219), 
    (2385,10436), (6494,10436), (10219,10436), (12864,10436), (13358,10436), (13425,10436), (15643,10436), (16204,10436), 
    (10079,12277), (172,12864), (1409,12864), (1832,12864), (2671,12864), (3660,12864), (5751,12864), (6504,12864), 
    (7189,12864), (8444,12864), (9632,12864), (10436,12864), (12887,12864), (13239,12864), (16124,12864), (16175,12864), 
    (16388,12864), (2385,12887), (6494,12887), (10219,12887), (12864,12887), (13358,12887), (13425,12887), (15643,12887), 
    (16204,12887), (10079,13158), (2385,13239), (6494,13239), (10219,13239), (12864,13239), (13358,13239), (13425,13239), 
    (15643,13239), (16204,13239), (172,13358), (1409,13358), (1832,13358), (2671,13358), (3660,13358), (5751,13358), 
    (6504,13358), (7189,13358), (8444,13358), (9632,13358), (10436,13358), (12887,13358), (13239,13358), (16124,13358), 
    (16175,13358), (16388,13358), (10079,13364), (172,13425), (1409,13425), (1832,13425), (3660,13425), (5751,13425), 
    (6504,13425), (7189,13425), (8444,13425), (9632,13425), (10079,13425), (10436,13425), (12887,13425), (13239,13425), 
    (16124,13425), (16388,13425), (2671,13677), (16175,13677), (2671,14733), (16175,14733), (172,15643), (1409,15643), 
    (1832,15643), (2671,15643), (3660,15643), (5751,15643), (6504,15643), (7189,15643), (8444,15643), (9632,15643), 
    (10436,15643), (12887,15643), (13239,15643), (16124,15643), (16175,15643), (16388,15643), (10079,15685), (2671,15910), 
    (16175,15910), (2385,16124), (6494,16124), (10219,16124), (12864,16124), (13358,16124), (13425,16124), (15643,16124), 
    (16204,16124), (2385,16175), (4092,16175), (12277,16175), (13158,16175), (13364,16175), (13425,16175), (15685,16175), 
    (16204,16175), (172,16204), (1409,16204), (1832,16204), (3660,16204), (5751,16204), (6504,16204), (7189,16204), 
    (8444,16204), (9632,16204), (10079,16204), (10436,16204), (12887,16204), (13239,16204), (16124,16204), (16388,16204), 
    (2385,16388), (6494,16388), (10219,16388), (12864,16388), (13358,16388), (13425,16388), (15643,16388), (16204,16388)]
def addsList : List Point := [
    (2385,221), (6494,221), (10219,221), (12864,221), (13364,221), (13425,221), (15685,221), (16204,221), 
    (2385,1825), (6494,1825), (10219,1825), (12864,1825), (13358,1825), (13425,1825), (15685,1825), (16204,1825), 
    (2385,2182), (4092,2182), (12277,2182), (13158,2182), (13364,2182), (13425,2182), (15685,2182), (16204,2182), 
    (221,2385), (1825,2385), (3810,2385), (5408,2385), (6110,2385), (6846,2385), (7525,2385), (9681,2385), 
    (10429,2385), (10845,2385), (12844,2385), (12888,2385), (16046,2385), (16125,2385), (2385,3810), (6494,3810), 
    (10219,3810), (12864,3810), (13358,3810), (13425,3810), (15685,3810), (16204,3810), (6110,4092), (7525,4092), 
    (12844,4092), (16046,4092), (2385,5408), (6494,5408), (10219,5408), (12864,5408), (13358,5408), (13425,5408), 
    (15643,5408), (16204,5408), (2385,6093), (4092,6093), (12277,6093), (13158,6093), (13364,6093), (13425,6093), 
    (15685,6093), (16204,6093), (6494,6110), (10219,6110), (12864,6110), (13358,6110), (13677,6110), (14733,6110), 
    (15643,6110), (15910,6110), (221,6494), (1825,6494), (2182,6494), (3810,6494), (5408,6494), (6093,6494), 
    (6846,6494), (9681,6494), (10429,6494), (10845,6494), (12888,6494), (15822,6494), (16125,6494), (2385,6846), 
    (6494,6846), (10219,6846), (12864,6846), (13358,6846), (13425,6846), (15643,6846), (16204,6846), (6494,7525), 
    (10219,7525), (12864,7525), (13358,7525), (13677,7525), (14733,7525), (15643,7525), (15910,7525), (2385,9681), 
    (6494,9681), (10219,9681), (12864,9681), (13358,9681), (13425,9681), (15643,9681), (16204,9681), (221,10219), 
    (1825,10219), (2182,10219), (3810,10219), (5408,10219), (6093,10219), (6846,10219), (9681,10219), (10429,10219), 
    (10845,10219), (12888,10219), (15822,10219), (16125,10219), (2385,10429), (6494,10429), (10219,10429), (12864,10429), 
    (13358,10429), (13425,10429), (15643,10429), (16204,10429), (2385,10845), (6494,10845), (10219,10845), (12864,10845), 
    (13358,10845), (13425,10845), (15643,10845), (16204,10845), (6110,12277), (7525,12277), (12844,12277), (16046,12277), 
    (6494,12844), (10219,12844), (12864,12844), (13358,12844), (13677,12844), (14733,12844), (15643,12844), (15910,12844), 
    (221,12864), (1825,12864), (2182,12864), (3810,12864), (5408,12864), (6093,12864), (6846,12864), (9681,12864), 
    (10429,12864), (10845,12864), (12888,12864), (15822,12864), (16125,12864), (2385,12888), (6494,12888), (10219,12888), 
    (12864,12888), (13358,12888), (13425,12888), (15643,12888), (16204,12888), (6110,13158), (7525,13158), (12844,13158), 
    (16046,13158), (221,13358), (1825,13358), (2182,13358), (3810,13358), (5408,13358), (6093,13358), (6846,13358), 
    (9681,13358), (10845,13358), (12888,13358), (15822,13358), (16125,13358), (6110,13364), (7525,13364), (10429,13364), 
    (12844,13364), (16046,13364), (221,13425), (1825,13425), (3810,13425), (5408,13425), (6110,13425), (6846,13425), 
    (7525,13425), (9681,13425), (10429,13425), (10845,13425), (12844,13425), (12888,13425), (16046,13425), (16125,13425), 
    (2182,13677), (6093,13677), (15822,13677), (2182,14733), (6093,14733), (15822,14733), (221,15643), (1825,15643), 
    (2182,15643), (3810,15643), (5408,15643), (6093,15643), (6846,15643), (10845,15643), (12888,15643), (15822,15643), 
    (16125,15643), (6110,15685), (7525,15685), (9681,15685), (10429,15685), (12844,15685), (16046,15685), (2385,15822), 
    (4092,15822), (12277,15822), (13158,15822), (13364,15822), (13425,15822), (15685,15822), (16204,15822), (2182,15910), 
    (6093,15910), (15822,15910), (6494,16046), (10219,16046), (12864,16046), (13358,16046), (13677,16046), (14733,16046), 
    (15643,16046), (15910,16046), (2385,16125), (6494,16125), (10219,16125), (12864,16125), (13364,16125), (13425,16125), 
    (15685,16125), (16204,16125), (221,16204), (1825,16204), (3810,16204), (5408,16204), (6110,16204), (6846,16204), 
    (7525,16204), (9681,16204), (10429,16204), (10845,16204), (12844,16204), (12888,16204), (16046,16204), (16125,16204)]
def drops : Finset Point := dropsList.toFinset
def adds : Finset Point := addsList.toFinset

def inRect (p : Point) (i : Fin 7) : Bool :=
  (tList (rectLabels i).1).contains p.1 && (tList (rectLabels i).2).contains p.2

theorem inRect_iff (p : Point) (i : Fin 7) : inRect p i = true ↔ p ∈ rect i := by
  simp [inRect,rect,Bool.and_eq_true,memTList]

def inCore (p : Point) : Bool := (List.finRange 7).any (inRect p)

theorem inCore_iff (p : Point) : inCore p = true ↔ p ∈ core := by
  simp [inCore,core,List.any_eq_true,inRect_iff]

theorem dropOK : dropsList.all inCore = true := by native_decide
theorem freshOK : addsList.all (fun p => !inCore p) = true := by native_decide
theorem dropCard : drops.card = 272 := by native_decide
theorem addCard : adds.card = 272 := by native_decide

theorem dropsSubset : drops ⊆ core := by
  intro p hp
  apply (inCore_iff p).mp
  exact List.all_eq_true.mp dropOK p (by simpa [drops] using hp)

theorem addsFresh : Disjoint adds core := by
  rw [Finset.disjoint_left]
  intro p hp hc
  have hh := List.all_eq_true.mp freshOK p (by simpa [adds] using hp)
  rw [(inCore_iff p).mpr hc] at hh
  contradiction

def pointConf (p q : Point) : Bool := wconf p.1 q.1 && wconf p.2 q.2

theorem pointConf_iff (p q : Point) : pointConf p q = true ↔ conflict G10 p q := by
  rw [conflict_strongProd_iff,pointConf,Bool.and_eq_true,conflict_G5,conflict_G5]

theorem addedOK : addsList.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  native_decide

theorem addedIndependent : G10.IsIndepSet ↑adds := by
  intro p hp q hq hn ha
  have h₁ := List.all_eq_true.mp addedOK p (by simpa [adds] using hp)
  have h₂ := List.all_eq_true.mp h₁ q (by simpa [adds] using hq)
  simp only [Bool.or_eq_true,beq_iff_eq] at h₂
  rcases h₂ with he | hf
  · exact hn he
  · rw [(pointConf_iff p q).mpr (Or.inr ha)] at hf
    contradiction

/-- Only points in the closed confusability fibre of an insertion need
    inspection. Every such original point must occur in the removal list. -/
def fibreOK (p : Point) (i : Fin 7) : Bool :=
  ((tList (rectLabels i).1).filter (wconf p.1)).all (fun x =>
    ((tList (rectLabels i).2).filter (wconf p.2)).all (fun y => dropsList.contains (x,y)))

theorem allFibresOK : addsList.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  native_decide

theorem removedEveryConflict (p q : Point) (hp : p ∈ adds) (hq : q ∈ core)
    (hc : conflict G10 p q) : q ∈ drops := by
  obtain ⟨i,_,hqi⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hqi
  have hc' := conflict_strongProd_iff.mp hc
  have h₁ := List.all_eq_true.mp allFibresOK p (by simpa [adds] using hp)
  have h₂ := List.all_eq_true.mp h₁ i (List.mem_finRange i)
  have hx' : q.1 ∈ (tList (rectLabels i).1).filter (wconf p.1) :=
    List.mem_filter.mpr ⟨(memTList _ _).mpr hx,(conflict_G5 _ _).mp hc'.1⟩
  have hy' : q.2 ∈ (tList (rectLabels i).2).filter (wconf p.2) :=
    List.mem_filter.mpr ⟨(memTList _ _).mpr hy,(conflict_G5 _ _).mp hc'.2⟩
  have h₃ := List.all_eq_true.mp h₂ q.1 hx'
  have h₄ := List.all_eq_true.mp h₃ q.2 hy'
  simpa [drops] using h₄

def kept : Finset Point := core \ drops
def side : Finset Point := kept ∪ adds

theorem keptIndependent : G10.IsIndepSet ↑kept := by
  intro p hp q hq hn ha
  exact coreIndependent (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1 hn ha

theorem keptAddsSep : Sep G10 kept adds := by
  intro p hp q hq hc
  exact (Finset.mem_sdiff.mp hp).2
    (removedEveryConflict q p hq (Finset.mem_sdiff.mp hp).1 (conflict_symm hc))

theorem sideIndependent : G10.IsIndepSet ↑side := by
  intro p hp q hq hn ha
  rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
  · exact keptIndependent hp hq hn ha
  · exact keptAddsSep p hp q hq (Or.inr ha)
  · exact keptAddsSep q hq p hp (Or.inr ha.symm)
  · exact addedIndependent hp hq hn ha

theorem sideCard : side.card = 134753 := by
  have hd : Disjoint kept adds := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact keptAddsSep p hp p hq (Or.inl rfl)
  rw [side,Finset.card_union_of_disjoint hd,kept,Finset.card_sdiff_of_subset dropsSubset,
    coreCard,dropCard,addCard]

def evenPair : Finset Point := evenProduct evenBase oddBase evenBase oddBase

def avoidPair (p : Point) : Bool :=
  !((hit G5 evenBase p.1 && hit G5 evenBase p.2) ||
    (hit G5 oddBase p.1 && hit G5 oddBase p.2))

theorem farPair (S : Finset Point) : far G10 S evenPair = S.filter (fun p => avoidPair p = true) := by
  ext p
  simp only [far,evenPair,evenProduct,hitUnion,hitProduct,avoidPair,Finset.mem_filter,Bool.not_eq_true]

def tHist (i : Fin 21) : Counts :=
  Counts.ofProfile (profile (tSet i) (graphMask G5 evenBase oddBase))

def tExpected : Fin 7 → Counts :=
  ![⟨0,320,39,0⟩,⟨0,206,0,116⟩,⟨0,2,0,17⟩,⟨0,2,0,24⟩,
    ⟨0,2,6,0⟩,⟨0,2,6,0⟩,⟨0,2,6,0⟩]

theorem tHistMatches : ∀ i : Fin 7, tHist ⟨i.val,by omega⟩ = tExpected i := by native_decide

theorem rectFarCard (i : Fin 7) : (far G10 (rect i) evenPair).card =
    ((tHist (rectLabels i).1).mul (tHist (rectLabels i).2)).avoid := by
  change ((rect i).filter (fun x => (graphMask G10 evenPair
      (oddProduct evenBase oddBase evenBase oddBase) x).1 = false)).card = _
  rw [cardAvoidEven]
  unfold rect evenPair
  rw [graphProfileProduct,graphProfileProduct]
  simp [Counts.avoid,Counts.mul,Counts.ofProfile,tHist,Counts.get_ofProfile]

theorem coreFarCard : (far G10 core evenPair).card = 27480 := by
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∀ j ∈ (Finset.univ : Finset (Fin 7)), i ≠ j →
      Disjoint (far G10 (rect i) evenPair) (far G10 (rect j) evenPair) := by
    intro i _ j _ hn
    rw [Finset.disjoint_left]
    intro p hp hq
    exact rectSep i j hn p (Finset.mem_filter.mp hp).1 p (Finset.mem_filter.mp hq).1 (Or.inl rfl)
  change (((Finset.univ : Finset (Fin 7)).biUnion rect).filter
    (fun x => hit G10 evenPair x = false)).card = _
  rw [Finset.filter_biUnion,Finset.card_biUnion hd]
  have h : (∑ i : Fin 7, (far G10 (rect i) evenPair).card) =
      ∑ i : Fin 7, ((tHist (rectLabels i).1).mul (tHist (rectLabels i).2)).avoid :=
    Finset.sum_congr rfl (fun i _ => rectFarCard i)
  rw [h]
  have hh : ∀ i : Fin 7, ((tHist (rectLabels i).1).mul (tHist (rectLabels i).2)).avoid =
      (![24960,12,12,12,12,1236,1236] : Fin 7 → Nat) i := by
    intro i
    fin_cases i
    · change ((tHist 0).mul (tHist 0)).avoid = 24960
      simp only [show tHist 0 = tExpected 0 from tHistMatches 0]
      decide
    · change ((tHist 5).mul (tHist 3)).avoid = 12
      simp only [show tHist 5 = tExpected 5 from tHistMatches 5, show tHist 3 = tExpected 3 from tHistMatches 3]
      decide
    · change ((tHist 6).mul (tHist 2)).avoid = 12
      simp only [show tHist 6 = tExpected 6 from tHistMatches 6, show tHist 2 = tExpected 2 from tHistMatches 2]
      decide
    · change ((tHist 3).mul (tHist 6)).avoid = 12
      simp only [show tHist 3 = tExpected 3 from tHistMatches 3, show tHist 6 = tExpected 6 from tHistMatches 6]
      decide
    · change ((tHist 2).mul (tHist 5)).avoid = 12
      simp only [show tHist 2 = tExpected 2 from tHistMatches 2, show tHist 5 = tExpected 5 from tHistMatches 5]
      decide
    · change ((tHist 4).mul (tHist 1)).avoid = 1236
      simp only [show tHist 4 = tExpected 4 from tHistMatches 4, show tHist 1 = tExpected 1 from tHistMatches 1]
      decide
    · change ((tHist 1).mul (tHist 4)).avoid = 1236
      simp only [show tHist 1 = tExpected 1 from tHistMatches 1, show tHist 4 = tExpected 4 from tHistMatches 4]
      decide
  simp_rw [hh]
  decide

theorem dropFarCard : (far G10 drops evenPair).card = 120 := by
  rw [farPair]
  native_decide

theorem addFarCard : (far G10 adds evenPair).card = 152 := by
  rw [farPair]
  native_decide

theorem farDiff : far G10 kept evenPair = far G10 core evenPair \ far G10 drops evenPair := by
  ext p
  simp [kept,far,Finset.mem_sdiff]
  tauto

theorem farSideUnion : far G10 side evenPair = far G10 kept evenPair ∪ far G10 adds evenPair := by
  ext p
  simp [side,far,Finset.mem_union]
  tauto

theorem sideFarCard : (far G10 side evenPair).card = 27512 := by
  have hd : Disjoint (far G10 kept evenPair) (far G10 adds evenPair) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact keptAddsSep p (Finset.mem_filter.mp hp).1 p (Finset.mem_filter.mp hq).1 (Or.inl rfl)
  have hsub : far G10 drops evenPair ⊆ far G10 core evenPair := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨dropsSubset h.1,h.2⟩
  rw [farSideUnion,Finset.card_union_of_disjoint hd,farDiff,
    Finset.card_sdiff_of_subset hsub,coreFarCard,dropFarCard,addFarCard]

#print axioms sideIndependent
#print axioms sideCard
#print axioms sideFarCard
end FalsifaiC7.TenSide
