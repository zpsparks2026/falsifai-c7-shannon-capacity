import FalsifaiC7.TenSideExchange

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

def evenPair : Finset Point := evenProduct evenBase oddBase evenBase oddBase

def avoidPair (p : Point) : Bool :=
  !((hit G5 evenBase p.1 && hit G5 evenBase p.2) ||
    (hit G5 oddBase p.1 && hit G5 oddBase p.2))

theorem farPair (S : Finset Point) : far G10 S evenPair = S.filter (fun p => avoidPair p = true) := by
  ext p
  have hnot (b : Bool) : ((!b) = true) ↔ b = false := by cases b <;> decide
  simp only [far,evenPair,evenProduct,hitUnion,hitProduct,avoidPair,Finset.mem_filter,hnot]

def tHist (i : Fin 21) : Counts :=
  Counts.ofProfile (profile (tSet i) (graphMask G5 evenBase oddBase))

def tExpected : Fin 7 → Counts :=
  ![⟨0,320,39,0⟩,⟨0,206,0,116⟩,⟨0,2,0,17⟩,⟨0,2,0,24⟩,
    ⟨0,2,6,0⟩,⟨0,2,6,0⟩,⟨0,2,6,0⟩]

theorem tHistMatches : ∀ i : Fin 7, tHist ⟨i.val,by omega⟩ = tExpected i := by native_decide

/-- Exact rectangle avoidance follows from the already verified four-state
    convolution, with all graph and set data abstract during elaboration. -/
theorem productFarCard {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S E O : Finset V) (T E' O' : Finset W) :
    (far (strongProd G H) (S ×ˢ T) (evenProduct E O E' O')).card =
      ((Counts.ofProfile (profile S (graphMask G E O))).mul
        (Counts.ofProfile (profile T (graphMask H E' O')))).avoid := by
  change ((S ×ˢ T).filter (fun x => (graphMask (strongProd G H)
    (evenProduct E O E' O') (oddProduct E O E' O') x).1 = false)).card = _
  rw [cardAvoidEven]
  let a := Counts.ofProfile (profile S (graphMask G E O))
  let b := Counts.ofProfile (profile T (graphMask H E' O'))
  change _ = (a.mul b).get (false,false) + (a.mul b).get (false,true)
  have ha : a.get = profile S (graphMask G E O) :=
    funext (Counts.get_ofProfile _)
  have hb : b.get = profile T (graphMask H E' O') :=
    funext (Counts.get_ofProfile _)
  rw [graphProfileProduct,graphProfileProduct,Counts.get_mul,Counts.get_mul,ha,hb]

theorem rectFarCard (i : Fin 7) : (far G10 (rect i) evenPair).card =
    ((tHist (rectLabels i).1).mul (tHist (rectLabels i).2)).avoid :=
  productFarCard G5 G5 (tSet (rectLabels i).1) evenBase oddBase
    (tSet (rectLabels i).2) evenBase oddBase

theorem coreFarCard : (far G10 core evenPair).card = 27480 := by
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∀ j ∈ (Finset.univ : Finset (Fin 7)), i ≠ j →
      Disjoint (far G10 (rect i) evenPair) (far G10 (rect j) evenPair) := by
    intro i _ j _ hn
    rw [Finset.disjoint_left]
    intro p hp hq
    exact rectSep i j hn p (Finset.mem_filter.mp hp).1 p (Finset.mem_filter.mp hq).1 (Or.inl rfl)
  change (((Finset.univ : Finset (Fin 7)).biUnion rect).filter
    (fun x => hit G10 evenPair x = false)).card = _
  rw [Finset.filter_biUnion]
  change ((Finset.univ : Finset (Fin 7)).biUnion (fun i => far G10 (rect i) evenPair)).card = _
  rw [Finset.card_biUnion hd]
  have h : (∑ i : Fin 7, (far G10 (rect i) evenPair).card) =
      ∑ i : Fin 7, ((tHist (rectLabels i).1).mul (tHist (rectLabels i).2)).avoid :=
    Finset.sum_congr rfl (fun i _ => rectFarCard i)
  rw [h]
  have hh : ∀ i : Fin 7, ((tHist (rectLabels i).1).mul (tHist (rectLabels i).2)).avoid =
      (![24960,12,12,12,12,1236,1236] : Fin 7 → Nat) i := by
    intro i
    fin_cases i
    · change ((tHist 0).mul (tHist 0)).avoid = 24960
      simp only [show tHist 0 = tExpected 0 from tHistMatches 0]
      decide
    · change ((tHist 5).mul (tHist 3)).avoid = 12
      simp only [show tHist 5 = tExpected 5 from tHistMatches 5, show tHist 3 = tExpected 3 from tHistMatches 3]
      decide
    · change ((tHist 6).mul (tHist 2)).avoid = 12
      simp only [show tHist 6 = tExpected 6 from tHistMatches 6, show tHist 2 = tExpected 2 from tHistMatches 2]
      decide
    · change ((tHist 3).mul (tHist 6)).avoid = 12
      simp only [show tHist 3 = tExpected 3 from tHistMatches 3, show tHist 6 = tExpected 6 from tHistMatches 6]
      decide
    · change ((tHist 2).mul (tHist 5)).avoid = 12
      simp only [show tHist 2 = tExpected 2 from tHistMatches 2, show tHist 5 = tExpected 5 from tHistMatches 5]
      decide
    · change ((tHist 4).mul (tHist 1)).avoid = 1236
      simp only [show tHist 4 = tExpected 4 from tHistMatches 4, show tHist 1 = tExpected 1 from tHistMatches 1]
      decide
    · change ((tHist 1).mul (tHist 4)).avoid = 1236
      simp only [show tHist 1 = tExpected 1 from tHistMatches 1, show tHist 4 = tExpected 4 from tHistMatches 4]
      decide
  simp_rw [hh]
  decide


#print axioms farPair
#print axioms productFarCard
#print axioms rectFarCard
#print axioms coreFarCard

end FalsifaiC7.TenSide
