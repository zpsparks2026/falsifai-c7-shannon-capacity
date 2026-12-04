/- Copyright (c) 2026 Zach Sparks (falsIF.ai). MIT.
   Parity-neighborhood calculus for the public C7 mathematical certificate.
   Source draft: compiler verification and integration are tracked separately. -/
import ShannonBounds.Layered
import Mathlib.Tactic

namespace FalsifaiC7.Parity
open ShannonBounds SimpleGraph
open scoped BigOperators

abbrev Mask := Bool × Bool

/-- Reachable even and odd parities under XOR composition. -/
def combine (a b : Mask) : Mask :=
  ((a.1 && b.1) || (a.2 && b.2), (a.1 && b.2) || (a.2 && b.1))

def bucket {V : Type*} [DecidableEq V]
    (S : Finset V) (f : V → Mask) (m : Mask) : Finset V :=
  S.filter (fun x => f x = m)

def profile {V : Type*} [DecidableEq V]
    (S : Finset V) (f : V → Mask) (m : Mask) : Nat :=
  (bucket S f m).card

def indices (m : Mask) : Finset (Mask × Mask) :=
  Finset.univ.filter (fun p => combine p.1 p.2 = m)

def convolution (a b : Mask → Nat) (m : Mask) : Nat :=
  ∑ p ∈ indices m, a p.1 * b p.2

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem bucketProduct (S : Finset V) (T : Finset W)
    (f : V → Mask) (g : W → Mask) (m : Mask) :
    bucket (S ×ˢ T) (fun x => combine (f x.1) (g x.2)) m =
      (indices m).biUnion (fun p => bucket S f p.1 ×ˢ bucket T g p.2) := by
  ext x
  simp only [bucket, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
    indices, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hx,hy⟩,hm⟩
    exact ⟨(f x.1,g x.2), hm, ⟨⟨hx,rfl⟩,⟨hy,rfl⟩⟩⟩
  · rintro ⟨p,hp,⟨⟨hx,hf⟩,⟨hy,hg⟩⟩⟩
    exact ⟨⟨hx,hy⟩, by rw [hf,hg]; exact hp⟩

/-- All four histogram counts follow from a disjoint union of physical rectangles. -/
theorem profileProduct (S : Finset V) (T : Finset W)
    (f : V → Mask) (g : W → Mask) (m : Mask) :
    profile (S ×ˢ T) (fun x => combine (f x.1) (g x.2)) m =
      convolution (profile S f) (profile T g) m := by
  have hd : ∀ p ∈ indices m, ∀ q ∈ indices m, p ≠ q →
      Disjoint (bucket S f p.1 ×ˢ bucket T g p.2)
        (bucket S f q.1 ×ˢ bucket T g q.2) := by
    intro p _ q _ hn
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_product, bucket, Finset.mem_filter] at hx hy
    exact hn (Prod.ext (hx.1.2.symm.trans hy.1.2) (hx.2.2.symm.trans hy.2.2))
  unfold profile convolution
  rw [bucketProduct, Finset.card_biUnion hd]
  exact Finset.sum_congr rfl (fun p _ => Finset.card_product _ _)

/-- Absence of an even neighbor is exactly the sum of the empty and odd-only buckets. -/
theorem cardAvoidEven (S : Finset V) (f : V → Mask) :
    (S.filter (fun x => (f x).1 = false)).card =
      profile S f (false,false) + profile S f (false,true) := by
  have he : S.filter (fun x => (f x).1 = false) =
      bucket S f (false,false) ∪ bucket S f (false,true) := by
    ext x
    rcases h : f x with ⟨a,b⟩
    cases a <;> cases b <;> simp [bucket,h]
  have hd : Disjoint (bucket S f (false,false)) (bucket S f (false,true)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    have h3 : (false,false) = (false,true) := h1.symm.trans h2
    cases h3
  rw [he, Finset.card_union_of_disjoint hd]
  rfl

section Graphs
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

def hit (S : Finset V) (x : V) : Bool :=
  decide (∃ y ∈ S, conflict G x y)

theorem hit_iff (S : Finset V) (x : V) :
    hit G S x = true ↔ ∃ y ∈ S, conflict G x y := by
  simp [hit]

theorem bool_eq_of_iff {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem hitUnion (S T : Finset V) (x : V) :
    hit G (S ∪ T) x = (hit G S x || hit G T x) := by
  apply bool_eq_of_iff
  simp only [hit_iff, Bool.or_eq_true, Finset.mem_union]
  constructor
  · rintro ⟨y,hy,hc⟩
    rcases hy with hy | hy
    · exact Or.inl ⟨y,hy,hc⟩
    · exact Or.inr ⟨y,hy,hc⟩
  · rintro (⟨y,hy,hc⟩ | ⟨y,hy,hc⟩)
    · exact ⟨y,Or.inl hy,hc⟩
    · exact ⟨y,Or.inr hy,hc⟩

theorem hitProduct (S : Finset V) (T : Finset W) (x : V × W) :
    hit (strongProd G H) (S ×ˢ T) x = (hit G S x.1 && hit H T x.2) := by
  apply bool_eq_of_iff
  simp only [hit_iff, Bool.and_eq_true, Finset.mem_product, conflict_strongProd_iff]
  constructor
  · rintro ⟨z,⟨hx,hy⟩,hc⟩
    exact ⟨⟨z.1,hx,hc.1⟩,⟨z.2,hy,hc.2⟩⟩
  · rintro ⟨⟨u,hu,hcu⟩,⟨v,hv,hcv⟩⟩
    exact ⟨(u,v),⟨hu,hv⟩,⟨hcu,hcv⟩⟩

def evenProduct (E O : Finset V) (E' O' : Finset W) : Finset (V × W) :=
  (E ×ˢ E') ∪ (O ×ˢ O')

def oddProduct (E O : Finset V) (E' O' : Finset W) : Finset (V × W) :=
  (E ×ˢ O') ∪ (O ×ˢ E')

def graphMask (E O : Finset V) (x : V) : Mask :=
  (hit G E x,hit G O x)

/-- Closed-neighborhood masks obey the same XOR product rule as the physical parity sets. -/
theorem graphMaskProduct (E O : Finset V) (E' O' : Finset W) (x : V × W) :
    graphMask (strongProd G H) (evenProduct E O E' O') (oddProduct E O E' O') x =
      combine (graphMask G E O x.1) (graphMask H E' O' x.2) := by
  apply Prod.ext <;> simp [graphMask, evenProduct, oddProduct, hitUnion, hitProduct, combine]

theorem graphProfileProduct (S : Finset V) (T : Finset W)
    (E O : Finset V) (E' O' : Finset W) (m : Mask) :
    profile (S ×ˢ T)
      (graphMask (strongProd G H) (evenProduct E O E' O') (oddProduct E O E' O')) m =
    convolution (profile S (graphMask G E O)) (profile T (graphMask H E' O')) m := by
  have he : graphMask (strongProd G H) (evenProduct E O E' O') (oddProduct E O E' O') =
      fun x => combine (graphMask G E O x.1) (graphMask H E' O' x.2) :=
    funext (graphMaskProduct G H E O E' O')
  rw [he]
  exact profileProduct S T _ _ m

def far (S N : Finset V) : Finset V :=
  S.filter (fun x => hit G N x = false)

theorem farSeparated (S N : Finset V) : Sep G (far G S N) N := by
  intro x hx y hy hc
  have hf := (Finset.mem_filter.mp hx).2
  have hh := (hit_iff G N x).mpr ⟨y,hy,hc⟩
  rw [hf] at hh
  exact Bool.false_ne_true hh

end Graphs

structure Counts where
  empty : Nat
  evenOnly : Nat
  oddOnly : Nat
  both : Nat
deriving Repr, DecidableEq

def Counts.get (c : Counts) : Mask → Nat
  | (false,false) => c.empty
  | (true,false) => c.evenOnly
  | (false,true) => c.oddOnly
  | (true,true) => c.both

def Counts.ofProfile (f : Mask → Nat) : Counts :=
  ⟨f (false,false),f (true,false),f (false,true),f (true,true)⟩

theorem Counts.get_ofProfile (f : Mask → Nat) (m : Mask) :
    (Counts.ofProfile f).get m = f m := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def Counts.mul (a b : Counts) : Counts :=
  Counts.ofProfile (convolution a.get b.get)

theorem Counts.get_mul (a b : Counts) (m : Mask) :
    (a.mul b).get m = convolution a.get b.get m := by
  exact Counts.get_ofProfile _ _

def Counts.one : Counts := ⟨0,1,0,0⟩
def Counts.avoid (a : Counts) : Nat := a.empty + a.oddOnly

#print axioms profileProduct
#print axioms cardAvoidEven
#print axioms graphMaskProduct
#print axioms graphProfileProduct
#print axioms farSeparated
end FalsifaiC7.Parity
