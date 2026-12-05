import FalsifaiC7.AssemblyBase
import FalsifaiC7.TenSide

namespace FalsifaiC7.Assembly
open ShannonBounds SimpleGraph Letter FalsifaiC7.Gadget FalsifaiC7.Parity
open FalsifaiC7.PhysicalParity FalsifaiC7.FactorMasks FalsifaiC7.Factors
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

/-- The auxiliary side code with arity two lives first in a product graph. -/
def twoIsoFor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    strongProd G G ≃g strongPower G 2 :=
  (strongProd_congr (strongPower_one_iso G).symm (strongPower_one_iso G).symm).trans
    (strongPower_add_iso G 1 1).symm

theorem splitTwoFor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : Fin 2 → V) : (twoIsoFor G).symm x = (x 0,x 1) := rfl

theorem evenTwoFor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E O : Finset V) :
    (paritySet E O 2 false).image (twoIsoFor G).symm = evenProduct E O E O := by
  ext p
  rcases p with ⟨u,v⟩
  have h : (u,v) ∈ (paritySet E O 2 false).image (twoIsoFor G).symm ↔
      ∃ x ∈ paritySet E O 2 false, x 0 = u ∧ x 1 = v := by
    simp [Finset.mem_image,splitTwoFor]
  rw [h]
  constructor
  · rintro ⟨x,hx,h₁,h₂⟩
    obtain ⟨t,ht,hm⟩ := (memParity E O false x).mp hx
    have hsum : parityValue t = ((t 0).toNat+(t 1).toNat)%2 := by
      simp [parityValue,Fin.sum_univ_two]
    rw [hsum] at ht
    have hu := hm 0
    have hv := hm 1
    rw [h₁] at hu
    rw [h₂] at hv
    cases e₀ : t 0 <;> cases e₁ : t 1 <;>
      simp_all [evenProduct,Finset.mem_union,Finset.mem_product]
  · intro h
    simp only [evenProduct,Finset.mem_union,Finset.mem_product] at h
    rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · refine ⟨![u,v],(memParity _ _ _ _).mpr ⟨fun _ => false,by decide,?_⟩,rfl,rfl⟩
      intro i
      fin_cases i <;> assumption
    · refine ⟨![u,v],(memParity _ _ _ _).mpr ⟨fun _ => true,by decide,?_⟩,rfl,rfl⟩
      intro i
      fin_cases i <;> assumption

def twoIso : strongProd G5 G5 ≃g strongPower G5 2 := twoIsoFor G5

theorem splitTwo (x : Fin 2 → BaseC7.Code) : twoIso.symm x = (x 0,x 1) :=
  splitTwoFor G5 x

theorem evenTwo : (paritySet evenBase oddBase 2 false).image twoIso.symm = TenSide.evenPair :=
  evenTwoFor G5 evenBase oddBase

#print axioms evenTwoFor

def sideTwo : Finset (Fin 2 → BaseC7.Code) := TenSide.side.image twoIso

theorem sideTwoIndependent : (strongPower G5 2).IsIndepSet ↑sideTwo := by
  intro x hx y hy hn ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact TenSide.sideIndependent hu hv (fun he => hn (congrArg twoIso he))
    (twoIso.map_rel_iff.mp ha)

theorem sideTwoCard : sideTwo.card = 134753 := by
  rw [sideTwo,Finset.card_image_of_injective _ twoIso.injective,TenSide.sideCard]

theorem sideTwoFar : (far (strongPower G5 2) sideTwo (paritySet evenBase oddBase 2 false)).card = 27512 := by
  have h := farImage twoIso.symm sideTwo (paritySet evenBase oddBase 2 false)
  have hside : sideTwo.image twoIso.symm = TenSide.side := imageInverse twoIso.toEquiv _
  rw [hside,evenTwo] at h
  have hh := congrArg Finset.card h
  rw [Finset.card_image_of_injective _ twoIso.symm.injective,TenSide.sideFarCard] at hh
  exact hh.symm

def flatSide {k : Nat} (L : Block k) (S : Finset (Fin k → BaseC7.Code))
    (h : (strongPower G5 k).IsIndepSet ↑S) : Side L := ⟨S,h⟩

theorem flatSideJ {k : Nat} (L : Block k) (S : Finset (Fin k → BaseC7.Code))
    (h : (strongPower G5 k).IsIndepSet ↑S) : (flatSide L S h).j = S.card := rfl

theorem flatSideQ {k : Nat} (L : Block k) (S : Finset (Fin k → BaseC7.Code))
    (h : (strongPower G5 k).IsIndepSet ↑S) (ho : Ordinary L) :
    (flatSide L S h).q = (far (strongPower G5 k) S (paritySet evenBase oddBase k false)).card := by
  change (far (strongPower G5 k) S (L.P .N)).card = _
  rw [ho.1]

#print axioms sideTwoIndependent
#print axioms sideTwoFar
end FalsifaiC7.Assembly
