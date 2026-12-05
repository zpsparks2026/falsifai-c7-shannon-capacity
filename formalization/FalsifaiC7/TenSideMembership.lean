import FalsifaiC7.TenSideFinite

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8000

-- Avoid normalization of huge concrete sets by a style-only linter.
set_option linter.constructorNameAsVariable false

theorem memDropsList (p : Point) : p ∈ drops ↔ p ∈ dropsList := by
  change p ∈ dropsList.toFinset ↔ p ∈ dropsList
  exact List.mem_toFinset

theorem memAddsList (p : Point) : p ∈ adds ↔ p ∈ addsList := by
  change p ∈ addsList.toFinset ↔ p ∈ addsList
  exact List.mem_toFinset

theorem dropsSubset : drops ⊆ core := by
  intro p hp
  have hm : p ∈ dropsList := (memDropsList p).mp hp
  have hb : inCore p = true := List.all_eq_true.mp dropOK p hm
  exact (inCore_iff p).mp hb

theorem addsFresh : Disjoint adds core := by
  rw [Finset.disjoint_left]
  intro p hp hc
  have hm : p ∈ addsList := (memAddsList p).mp hp
  have hb : (!inCore p) = true := List.all_eq_true.mp freshOK p hm
  rw [(inCore_iff p).mpr hc] at hb
  exact Bool.false_ne_true hb

#print axioms dropsSubset
#print axioms addsFresh

end FalsifaiC7.TenSide
