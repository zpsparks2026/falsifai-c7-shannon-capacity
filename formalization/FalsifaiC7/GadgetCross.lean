/- Copyright (c) 2026 Zach Sparks (falsIF.ai). MIT.
   Cross-realization physical separation over a shared ordered product frame.
   Different right fibres separate; the shared N fibre uses the recursive
   source separation; shared A/D fibres use opposite parts of the same side. -/
import FalsifaiC7.GadgetIntegration

namespace FalsifaiC7.Gadget
open ShannonBounds SimpleGraph Letter FalsifaiC7.Parity
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : SimpleGraph W} [DecidableRel H.Adj]

theorem frameTrans {L S T : Seven G} (h : Frame L S) (h' : Frame S T) : Frame L T :=
  fun a ha => (h a ha).trans (h' a ha)

theorem flipTwiceFrame (L : Seven G) : Frame (flip (flip L)) L :=
  fun a _ => flipTwicePoints L a

def auxPairs : Letter → Letter → List (Fin 14 × Fin 14)
  | .N,.A => [(7,8),(10,11)]
  | .A,.N => [(8,7),(11,10)]
  | .N,.D => [(7,9),(12,13)]
  | .D,.N => [(9,7),(13,12)]
  | .A,.D => [(8,9)]
  | .D,.A => [(9,8)]
  | _,_ => []

/-- Every unresolved pair in the exact mixed fibre table has one of the
    recursively justified physical separations listed above. -/
theorem auxTable :
    ∀ a b : Letter, fixed a = false → fixed b = false → Letter.sep a b = true →
      ∀ p ∈ Mixed.table a, ∀ q ∈ Mixed.table b,
        Letter.sep p.2 q.2 = true ∨ (p.1,q.1) ∈ auxPairs a b := by
  intro a b
  cases a <;> cases b <;>
    simp only [Mixed.table, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] <;> decide

theorem mixedAuxSep (L S T : Seven G) (R : Seven H) (hs : Frame L S) (ht : Frame L T)
    (JH JV KH KV : Side L) (a b : Letter)
    (ha : fixed a = false) (hb : fixed b = false) (hab : Letter.sep a b = true)
    (hsource : Sep G (S.P a) (T.P b))
    (hH : (a = .N ∧ b = .A ∨ a = .A ∧ b = .N) → JH.points = KH.points)
    (hV : (a = .N ∧ b = .D ∨ a = .D ∧ b = .N) → JV.points = KV.points) :
    Sep (strongProd G H) ((mixed L S R hs JH JV).P a) ((mixed L T R ht KH KV).P b) := by
  apply Mixed.crossFamily
  intro p hp q hq
  rcases auxTable a b ha hb hab p hp q hq with hr | hl
  · exact Or.inr hr
  · apply Or.inl
    change Sep G (leftSets L S JH.points JV.points p.1) (leftSets L T KH.points KV.points q.1)
    cases a <;> cases b <;> simp [fixed,Letter.sep] at ha hb hab
    · simp only [auxPairs,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hl
      rcases hl with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
      · rw [hp',hq']
        exact hsource
      · rw [hp',hq']
        change Sep G (far G JH.points (L.P .N)) (near (G := G) KH.points (L.P .N))
        rw [← hH (Or.inl ⟨rfl,rfl⟩)]
        exact farNear _ _ JH.independent
    · simp only [auxPairs,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hl
      rcases hl with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
      · rw [hp',hq']
        exact hsource
      · rw [hp',hq']
        change Sep G (far G JV.points (L.P .N)) (near (G := G) KV.points (L.P .N))
        rw [← hV (Or.inl ⟨rfl,rfl⟩)]
        exact farNear _ _ JV.independent
    · simp only [auxPairs,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hl
      rcases hl with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
      · rw [hp',hq']
        exact hsource
      · rw [hp',hq']
        change Sep G (near (G := G) JH.points (L.P .N)) (far G KH.points (L.P .N))
        rw [← hH (Or.inr ⟨rfl,rfl⟩)]
        exact sepSymm (farNear _ _ JH.independent)
    · simp only [auxPairs,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hl
      obtain ⟨hp',hq'⟩ := hl
      rw [hp',hq']
      exact hsource
    · simp only [auxPairs,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hl
      rcases hl with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
      · rw [hp',hq']
        exact hsource
      · rw [hp',hq']
        change Sep G (near (G := G) JV.points (L.P .N)) (far G KV.points (L.P .N))
        rw [← hV (Or.inr ⟨rfl,rfl⟩)]
        exact sepSymm (farNear _ _ JV.independent)
    · simp only [auxPairs,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hl
      obtain ⟨hp',hq'⟩ := hl
      rw [hp',hq']
      exact hsource

section Powers
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {F : SimpleGraph X} [DecidableRel F.Adj]

theorem mixedPowerAuxSep {m n : Nat} (L S T : Seven (strongPower F m))
    (R : Seven (strongPower F n)) (hs : Frame L S) (ht : Frame L T)
    (JH JV KH KV : Side L) (a b : Letter)
    (ha : fixed a = false) (hb : fixed b = false) (hab : Letter.sep a b = true)
    (hsource : Sep (strongPower F m) (S.P a) (T.P b))
    (hH : (a = .N ∧ b = .A ∨ a = .A ∧ b = .N) → JH.points = KH.points)
    (hV : (a = .N ∧ b = .D ∨ a = .D ∧ b = .N) → JV.points = KV.points) :
    Sep (strongPower F (m+n)) ((mixedPower L S R hs JH JV).P a)
      ((mixedPower L T R ht KH KV).P b) :=
  sepImage _ (mixedAuxSep L S T R hs ht JH JV KH KV a b ha hb hab hsource hH hV)

end Powers
#print axioms auxTable
#print axioms mixedAuxSep
#print axioms mixedPowerAuxSep
end FalsifaiC7.Gadget
