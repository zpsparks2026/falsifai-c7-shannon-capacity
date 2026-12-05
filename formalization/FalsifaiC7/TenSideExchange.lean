import FalsifaiC7.TenSideConflicts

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

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem keepIndependent (C D : Finset V) (h : G.IsIndepSet ↑C) :
    G.IsIndepSet ↑(C \ D) := by
  intro p hp q hq hn ha
  exact h (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1 hn ha

theorem keepAddSep (C D A : Finset V)
    (h : ∀ p ∈ A, ∀ q ∈ C, conflict G p q → q ∈ D) :
    Sep G (C \ D) A := by
  intro p hp q hq hc
  exact (Finset.mem_sdiff.mp hp).2
    (h q hq p (Finset.mem_sdiff.mp hp).1 (conflict_symm hc))

theorem unionIndependent (K A : Finset V) (hk : G.IsIndepSet ↑K)
    (ha : G.IsIndepSet ↑A) (hs : Sep G K A) : G.IsIndepSet ↑(K ∪ A) := by
  intro p hp q hq hn hab
  rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
  · exact hk hp hq hn hab
  · exact hs p hp q hq (Or.inr hab)
  · exact hs q hq p hp (Or.inr hab.symm)
  · exact ha hp hq hn hab

theorem exchangeCardinality (C D A : Finset V) (hd : D ⊆ C)
    (hs : Sep G (C \ D) A) :
    ((C \ D) ∪ A).card = C.card - D.card + A.card := by
  have hdis : Disjoint (C \ D) A := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact hs p hp p hq (Or.inl rfl)
  rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hd]
end Generic

def kept : Finset Point := core \ drops
def side : Finset Point := kept ∪ adds

theorem keptIndependent : G10.IsIndepSet ↑kept :=
  keepIndependent core drops coreIndependent

theorem keptAddsSep : Sep G10 kept adds :=
  keepAddSep core drops adds (fun p hp q hq hc => removedEveryConflict p q hp hq hc)

theorem sideIndependent : G10.IsIndepSet ↑side :=
  unionIndependent kept adds keptIndependent addedIndependent keptAddsSep

theorem sideCard : side.card = 134753 := by
  have h : side.card = core.card - drops.card + adds.card :=
    exchangeCardinality core drops adds dropsSubset keptAddsSep
  rw [coreCard,dropCard,addCard] at h
  exact h

#print axioms sideIndependent
#print axioms sideCard

end FalsifaiC7.TenSide
