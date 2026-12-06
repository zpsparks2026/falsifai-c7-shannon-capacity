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

theorem tauDigits : ∀ x : BaseC7.Code,
    dgt 1 (tau x) = (9-dgt 7 x)%7 ∧
    dgt 7 (tau x) = dgt 343 x ∧
    dgt 49 (tau x) = dgt 1 x ∧
    dgt 343 (tau x) = (9-dgt 49 x)%7 ∧
    dgt 2401 (tau x) = dgt 2401 x := by
  intro x
  simpa only [tau, dgt] using
    FalsifaiC7.DigitArithmetic.digitsOfPack
      ((9-dgt 7 x)%7) (dgt 343 x) (dgt 1 x) ((9-dgt 49 x)%7) (dgt 2401 x)
      (Nat.mod_lt _ (by decide)) (dgt_lt 343 x) (dgt_lt 1 x)
      (Nat.mod_lt _ (by decide)) (dgt_lt 2401 x)

theorem tauInverse : ∀ x : BaseC7.Code, untau (tau x) = x := by
  intro x
  apply Fin.ext
  change (dgt 49 (tau x) + 7*((9-dgt 1 (tau x))%7) +
    49*((9-dgt 343 (tau x))%7) + 343*dgt 7 (tau x) +
    2401*dgt 2401 (tau x)) % 16807 = x.val
  rcases tauDigits x with ⟨h0,h1,h2,h3,h4⟩
  rw [h0,h1,h2,h3,h4,
    FalsifaiC7.DigitArithmetic.reflectionTwice _ (dgt_lt 7 x),
    FalsifaiC7.DigitArithmetic.reflectionTwice _ (dgt_lt 49 x)]
  exact FalsifaiC7.DigitArithmetic.codeReconstruction x

theorem tauInjective : Function.Injective tau := by
  intro x y h
  have hh := congrArg untau h
  simpa only [tauInverse] using hh

#print axioms tauDigits
#print axioms tauInverse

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
      separation (rectLabels i).2 (rectLabels j).2) = true := by decide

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

/- The variable-name style linter attempts an expensive whnf of the concrete
   core type and hit its separate 200000-heartbeat budget in run 10. The
   theorem, proof elaboration, kernel checking and axiom audit are unchanged. -/
set_option linter.constructorNameAsVariable false in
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
  decide


#print axioms rectLabelSep
#print axioms coreCard
#print axioms coreIndependent
#print axioms coreCard

end FalsifaiC7.TenSide
