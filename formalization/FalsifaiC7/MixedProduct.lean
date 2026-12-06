/- Copyright (c) 2026 Zach Sparks (falsIF.ai). MIT.
   Mathematical-only extension of BPZ Layered and LVfa's fibre table.
   Source draft; compiler status is recorded by CI, not asserted here. -/
import ShannonBounds.Substitutions
import ShannonBounds.PortRealisation
import Mathlib.Tactic

namespace FalsifaiC7.Mixed
open ShannonBounds SimpleGraph Letter
open scoped BigOperators

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : SimpleGraph W} [DecidableRel H.Adj]

/-- A heterogeneous rectangle is independent if each factor is independent. -/
theorem rectIndependent {P : Finset V} {Q : Finset W}
    (hp : G.IsIndepSet ↑P) (hq : H.IsIndepSet ↑Q) :
    (strongProd G H).IsIndepSet ↑(P ×ˢ Q) := by
  intro x hx y hy hn ha
  have hx' := Finset.mem_product.mp hx
  have hy' := Finset.mem_product.mp hy
  exact hn (Prod.ext
    (eq_of_conflict_of_indep hp hx'.1 hy'.1 ha.2.1)
    (eq_of_conflict_of_indep hq hx'.2 hy'.2 ha.2.2))

/-- One separated factor separates entire rectangles, including equality. -/
theorem rectSeparated {P P' : Finset V} {Q Q' : Finset W}
    (h : Sep G P P' ∨ Sep H Q Q') :
    Sep (strongProd G H) (P ×ˢ Q) (P' ×ˢ Q') := by
  intro x hx y hy hc
  have hx' := Finset.mem_product.mp hx
  have hy' := Finset.mem_product.mp hy
  have hc' := conflict_strongProd_iff.mp hc
  rcases h with h | h
  · exact h _ hx'.1 _ hy'.1 hc'.1
  · exact h _ hx'.2 _ hy'.2 hc'.2

/-- Left alphabet: B,N,A,D,O,H,V,Ns,As,Ds,farH,nearH,farV,nearV.
    Only the following 22 unordered physical separations are needed. -/
def edges : List (Fin 14 × Fin 14) :=
  [(0,4),(0,5),(0,6),(1,10),(1,12),(1,2),(1,3),(1,5),(1,6),
   (10,11),(12,13),(2,3),(2,5),(3,6),(4,7),(5,7),(5,8),(6,7),
   (6,9),(7,8),(7,9),(8,9)]

def leftSep (i j : Fin 14) : Bool :=
  edges.contains (i,j) || edges.contains (j,i)

def pieceSep (x y : Fin 14 × Letter) : Bool :=
  leftSep x.1 y.1 || Letter.sep x.2 y.2

/-- Exact fibre table of the heterogeneous product.
    The fixed four families agree with BPZ S2a. -/
def table : Letter → Finset (Fin 14 × Letter)
  | .B => {(0,.B),(5,.D),(6,.A),(3,.V),(2,.H)}
  | .N => {(7,.N),(10,.D),(12,.A)}
  | .A => {(8,.N),(11,.D)}
  | .D => {(9,.N),(13,.A)}
  | .O => {(4,.N),(1,.O)}
  | .H => {(5,.N),(1,.V)}
  | .V => {(6,.N),(1,.H)}

theorem withinTable :
    ∀ a : Letter, ∀ p ∈ table a, ∀ q ∈ table a,
      p ≠ q → pieceSep p q = true := by
  intro a
  cases a <;>
    simp only [table, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  all_goals (repeat' apply And.intro)
  all_goals (intro h; first | exact (h rfl).elim | decide)

theorem acrossTable :
    ∀ a b : Letter, Letter.sep a b = true →
      ∀ p ∈ table a, ∀ q ∈ table b, pieceSep p q = true := by
  intro a b
  cases a <;> cases b <;>
    simp only [table, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] <;> decide

def piece (L : Realisation (Fin 14) leftSep G)
    (R : Realisation Letter Letter.sep H) (p : Fin 14 × Letter) : Finset (V × W) :=
  L.P p.1 ×ˢ R.P p.2

theorem pieceIndependent (L : Realisation (Fin 14) leftSep G)
    (R : Realisation Letter Letter.sep H) (p : Fin 14 × Letter) :
    (strongProd G H).IsIndepSet ↑(piece L R p) :=
  rectIndependent (L.hindep p.1) (R.hindep p.2)

theorem pieceSeparated (L : Realisation (Fin 14) leftSep G)
    (R : Realisation Letter Letter.sep H) {p q : Fin 14 × Letter}
    (h : pieceSep p q = true) :
    Sep (strongProd G H) (piece L R p) (piece L R q) := by
  apply rectSeparated
  change (leftSep p.1 q.1 || Letter.sep p.2 q.2) = true at h
  simp only [Bool.or_eq_true] at h
  rcases h with hl | hr
  · exact Or.inl (L.hsep _ _ hl)
  · exact Or.inr (R.hsep _ _ hr)

def family (L : Realisation (Fin 14) leftSep G)
    (R : Realisation Letter Letter.sep H) (a : Letter) : Finset (V × W) :=
  (table a).biUnion (piece L R)

theorem familyIndependent (L : Realisation (Fin 14) leftSep G)
    (R : Realisation Letter Letter.sep H) (a : Letter) :
    (strongProd G H).IsIndepSet ↑(family L R a) := by
  intro x hx y hy hn ha
  obtain ⟨p,hp,hx'⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨q,hq,hy'⟩ := Finset.mem_biUnion.mp hy
  by_cases he : p = q
  · subst q
    exact pieceIndependent L R p hx' hy' hn ha
  · exact pieceSeparated L R (withinTable a p hp q hq he) x hx' y hy' (Or.inr ha)

theorem familySeparated (L : Realisation (Fin 14) leftSep G)
    (R : Realisation Letter Letter.sep H) (a b : Letter)
    (h : Letter.sep a b = true) :
    Sep (strongProd G H) (family L R a) (family L R b) := by
  intro x hx y hy hc
  obtain ⟨p,hp,hx'⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨q,hq,hy'⟩ := Finset.mem_biUnion.mp hy
  exact pieceSeparated L R (acrossTable a b h p hp q hq) x hx' y hy' hc

/-- Sound heterogeneous product, conditional only on the physical left realisation. -/
def assemble (L : Realisation (Fin 14) leftSep G)
    (R : Realisation Letter Letter.sep H) :
    Realisation Letter Letter.sep (strongProd G H) where
  P := family L R
  hindep := familyIndependent L R
  hsep := familySeparated L R

theorem familyCard (L : Realisation (Fin 14) leftSep G)
    (R : Realisation Letter Letter.sep H) (a : Letter) :
    (family L R a).card = ∑ p ∈ table a, L.w p.1 * R.w p.2 := by
  have hd : ∀ p ∈ table a, ∀ q ∈ table a, p ≠ q →
      Disjoint (piece L R p) (piece L R q) := by
    intro p hp q hq hpq
    rw [Finset.disjoint_left]
    intro x hx hy
    exact pieceSeparated L R (withinTable a p hp q hq hpq) x hx x hy (Or.inl rfl)
  rw [family, Finset.card_biUnion hd]
  exact Finset.sum_congr rfl (fun p _ => by simp [piece, Realisation.w, Finset.card_product])

/-- Cross-realisation rule for a shared right operand, with a physical left
    separation witness for each unresolved fibre. This is the interface for
    the recursive compatible-frame calculation. -/
theorem crossFamily (L L' : Realisation (Fin 14) leftSep G)
    (R : Realisation Letter Letter.sep H) (a b : Letter)
    (h : ∀ p ∈ table a, ∀ q ∈ table b,
      Sep G (L.P p.1) (L'.P q.1) ∨ Letter.sep p.2 q.2 = true) :
    Sep (strongProd G H) (family L R a) (family L' R b) := by
  intro x hx y hy hc
  obtain ⟨p,hp,hx'⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨q,hq,hy'⟩ := Finset.mem_biUnion.mp hy
  have hs : Sep G (L.P p.1) (L'.P q.1) ∨ Sep H (R.P p.2) (R.P q.2) := by
    rcases h p hp q hq with hl | hr
    · exact Or.inl hl
    · exact Or.inr (R.hsep _ _ hr)
  exact rectSeparated hs x hx' y hy' hc

#print axioms withinTable
#print axioms acrossTable
#print axioms assemble
#print axioms familyCard
#print axioms crossFamily
end FalsifaiC7.Mixed
