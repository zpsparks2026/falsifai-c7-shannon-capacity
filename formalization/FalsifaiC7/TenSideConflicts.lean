import FalsifaiC7.TenSideAdded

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

/-- The generic fibre check is sound for any two lists and predicates.
    No concrete graph or factor set is reduced in this argument. -/
theorem fibreListSound {V : Type*} [BEq (V × V)] [LawfulBEq (V × V)]
    (xs ys : List V) (a b : V → Bool) (ds : List (V × V))
    (h : (xs.filter a).all (fun x => (ys.filter b).all
      (fun y => ds.contains (x,y))) = true)
    (x y : V) (hx : x ∈ xs) (hy : y ∈ ys)
    (ha : a x = true) (hb : b y = true) : (x,y) ∈ ds := by
  have hx' : x ∈ xs.filter a := List.mem_filter.mpr ⟨hx,ha⟩
  have hy' : y ∈ ys.filter b := List.mem_filter.mpr ⟨hy,hb⟩
  have h₁ : (ys.filter b).all (fun y => ds.contains (x,y)) = true :=
    List.all_eq_true.mp h x hx'
  have h₂ : ds.contains (x,y) = true := List.all_eq_true.mp h₁ y hy'
  exact List.contains_iff_mem.mp h₂

theorem removedEveryConflict (p q : Point) (hp : p ∈ adds) (hq : q ∈ core)
    (hc : conflict G10 p q) : q ∈ drops := by
  have hcore : q ∈ (Finset.univ : Finset (Fin 7)).biUnion rect := hq
  obtain ⟨i,_,hqi⟩ := Finset.mem_biUnion.mp hcore
  have hr : q ∈ tSet (rectLabels i).1 ×ˢ tSet (rectLabels i).2 := hqi
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hr
  have hc' := conflict_strongProd_iff.mp hc
  have hp' : p ∈ addsList := (memAddsList p).mp hp
  have h₁ : (List.finRange 7).all (fibreOK p) = true :=
    List.all_eq_true.mp allFibresOK p hp'
  have h₂ : fibreOK p i = true := List.all_eq_true.mp h₁ i (List.mem_finRange i)
  have hmem : (q.1,q.2) ∈ dropsList :=
    fibreListSound (tList (rectLabels i).1) (tList (rectLabels i).2)
      (wconf p.1) (wconf p.2) dropsList h₂ q.1 q.2
      ((memTList _ _).mpr hx) ((memTList _ _).mpr hy)
      ((conflict_G5 _ _).mp hc'.1) ((conflict_G5 _ _).mp hc'.2)
  exact (memDropsList q).mpr hmem

#print axioms fibreListSound
#print axioms removedEveryConflict

end FalsifaiC7.TenSide
