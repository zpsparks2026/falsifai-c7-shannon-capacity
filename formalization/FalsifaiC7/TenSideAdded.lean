import FalsifaiC7.TenSideMembership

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

/-- Prove the list-check implication before specializing to concrete sets. -/
theorem independentOfList {V : Type*} [Fintype V] [DecidableEq V]
    [BEq V] [LawfulBEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → V → Bool)
    (hb : ∀ p q, b p q = true ↔ conflict G p q)
    (xs : List V)
    (h : xs.all (fun p => xs.all (fun q => p == q || !b p q)) = true) :
    G.IsIndepSet ↑xs.toFinset := by
  intro p hp q hq hn ha
  have hp' : p ∈ xs := List.mem_toFinset.mp hp
  have hq' : q ∈ xs := List.mem_toFinset.mp hq
  have h₁ : xs.all (fun q => p == q || !b p q) = true :=
    List.all_eq_true.mp h p hp'
  have h₂ : (p == q || !b p q) = true := List.all_eq_true.mp h₁ q hq'
  simp only [Bool.or_eq_true, beq_iff_eq] at h₂
  rcases h₂ with he | hf
  · exact hn he
  · rw [(hb p q).mpr (Or.inr ha)] at hf
    exact Bool.false_ne_true hf

theorem addedIndependent : G10.IsIndepSet ↑adds :=
  independentOfList G10 pointConf pointConf_iff addsList addedOK

#print axioms independentOfList
#print axioms addedIndependent

end FalsifaiC7.TenSide
