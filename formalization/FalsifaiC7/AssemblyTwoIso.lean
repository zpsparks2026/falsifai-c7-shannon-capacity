import FalsifaiC7.AssemblyBase

namespace FalsifaiC7.Assembly
open ShannonBounds SimpleGraph Letter FalsifaiC7.Gadget FalsifaiC7.Parity
open FalsifaiC7.PhysicalParity FalsifaiC7.FactorMasks FalsifaiC7.Factors
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8000

-- Style-only linter: avoid reduction of large physical Finsets.
set_option linter.constructorNameAsVariable false

/-- The auxiliary side code with arity two lives first in a product graph. -/
def twoIsoFor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    strongProd G G ≃g strongPower G 2 :=
  (strongProd_congr (strongPower_one_iso G).symm (strongPower_one_iso G).symm).trans
    (strongPower_add_iso G 1 1).symm

theorem splitTwoFor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Fin 2 → V) : (twoIsoFor G).symm x = (x 0,x 1) := rfl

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


#print axioms splitTwoFor
#print axioms evenTwoFor

end FalsifaiC7.Assembly
