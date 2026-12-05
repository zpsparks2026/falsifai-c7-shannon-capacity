import FalsifaiC7.TenSideAvoidChanges

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8000
-- Style-only linter; do not normalize large finite sets for variable names.
set_option linter.constructorNameAsVariable false

theorem farDiff : far G10 kept evenPair = far G10 core evenPair \ far G10 drops evenPair := by
  ext p
  simp only [kept,far,Finset.mem_filter,Finset.mem_sdiff]
  tauto

theorem farSideUnion : far G10 side evenPair = far G10 kept evenPair ∪ far G10 adds evenPair := by
  ext p
  simp only [side,far,Finset.mem_filter,Finset.mem_union]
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
