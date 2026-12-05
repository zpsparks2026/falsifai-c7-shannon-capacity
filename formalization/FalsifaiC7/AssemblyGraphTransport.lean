import FalsifaiC7.AssemblyTwoIso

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

section GraphTransport
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Independence is invariant under the actual graph isomorphism. -/
theorem independentImageFor (e : G ≃g H) (S : Finset V)
    (h : G.IsIndepSet ↑S) : H.IsIndepSet ↑(S.image e) := by
  intro x hx y hy hn ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact h hu hv (fun he => hn (congrArg e he)) (e.map_rel_iff.mp ha)

theorem cardinalImageFor (e : G ≃g H) (S : Finset V) :
    (S.image e).card = S.card :=
  Finset.card_image_of_injective _ e.injective

/-- Pull back the avoidance neighbourhood before evaluating its cardinality. -/
theorem farCardImageFor (e : G ≃g H) (S : Finset V) (N : Finset W) :
    (far H (S.image e) N).card = (far G S (N.image e.symm)).card := by
  have h := farImage e.symm (S.image e) N
  -- Use the exact graph-isomorphism coercions in the rewrite pattern.
  -- Rewriting directly with the Equiv lemma does not match these coercions.
  have hi := imageInverse e.toEquiv S
  change (S.image e).image e.symm = S at hi
  rw [hi] at h
  have hh := congrArg Finset.card h
  rw [Finset.card_image_of_injective _ e.symm.injective] at hh
  exact hh.symm
end GraphTransport

#print axioms independentImageFor
#print axioms cardinalImageFor
#print axioms farCardImageFor

end FalsifaiC7.Assembly
