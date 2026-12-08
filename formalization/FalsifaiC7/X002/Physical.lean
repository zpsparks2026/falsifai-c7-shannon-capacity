/- Frozen X002 physical side geometry and checked numeric binding.
   Candidate only until actual Lean compilation and axiom audit. -/
import FalsifaiC7.PhysicalParity
import FalsifaiC7.X002.Realisation
import FalsifaiC7.X002.HistTable
import FalsifaiC7.X002.SideNumericData

namespace FalsifaiC7.X002.Physical
open ShannonBounds SimpleGraph ShannonBounds.BaseC7
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open FalsifaiC7.FactorMasks (sigma sigma_injective sigma_conf evenBase oddBase)
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

def transformedFactorSet (i : Fin 88) : Finset BaseC7.Code :=
  (X002.factorSet i).image sigma

theorem numericSizes (i : Fin 88) : X002.expectedSizes i = SideNumeric.sizes i := by
  fin_cases i <;> rfl

theorem numericHist (i : Fin 88) : X002.expected i = SideNumeric.histograms i := by
  fin_cases i <;> rfl

theorem transformedSize (i : Fin 88) :
    (transformedFactorSet i).card = SideNumeric.sizes i := by
  rw [transformedFactorSet, Finset.card_image_of_injOn sigma_injective.injOn, X002.allSizes, numericSizes]

theorem transformedIndependent (i : Fin 88) :
    G5.IsIndepSet ↑(transformedFactorSet i) := by
  intro x hx y hy hn ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have huv : u ≠ v := fun h => hn (congrArg sigma h)
  exact X002.factorIndependent i hu hv huv ⟨huv, by simpa only [sigma_conf] using ha.2⟩

theorem transformedSep (i j : Fin 88) (h : X002.separation i j = true) :
    Sep G5 (transformedFactorSet i) (transformedFactorSet j) := by
  intro x hx y hy hc
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  apply X002.crossSound i j h u hu v hv
  apply (conflict_G5 u v).mpr
  simpa only [sigma_conf] using (conflict_G5 (sigma u) (sigma v)).mp hc

def transformedRealisation : Realisation (Fin 88) X002.separation G5 where
  P := transformedFactorSet
  hindep := transformedIndependent
  hsep := transformedSep

theorem oneHist (x : Fin 1 → Fin 88) (m : Mask) :
    profile (wordSet transformedRealisation x)
      (graphMask (strongPower G5 1) (paritySet evenBase oddBase 1 false)
        (paritySet evenBase oddBase 1 true)) m = (SideNumeric.histograms (x 0)).get m := by
  have h := profileImage (strongPower_one_iso G5) (wordSet transformedRealisation x)
    (paritySet evenBase oddBase 1 false) (paritySet evenBase oddBase 1 true) m
  rw [wordOne,parityOne,parityOne] at h
  change profile (transformedFactorSet (x 0)) (graphMask G5 evenBase oddBase) m = _ at h
  rw [← h]
  exact (histMatches _ _).trans (congrArg (fun c : Counts => c.get m) (numericHist _))

theorem rowHist (k : Nat) (x : Fin (k+1) → Fin 88) (m : Mask) :
    profile (wordSet transformedRealisation x)
      (graphMask (strongPower G5 (k+1)) (paritySet evenBase oddBase (k+1) false)
        (paritySet evenBase oddBase (k+1) true)) m = (SideNumeric.rowProfile k x).get m := by
  induction k generalizing m with
  | zero => exact oneHist x m
  | succ k ih =>
    let e := strongPower_add_iso G5 (k+1) 1
    let xl : Fin (k+1) → Fin 88 := fun i => x (Fin.castAdd 1 i)
    let xr : Fin 1 → Fin 88 := fun i => x (Fin.natAdd (k+1) i)
    have h := profileImage e (wordSet transformedRealisation x)
      (paritySet evenBase oddBase (k+1+1) false)
      (paritySet evenBase oddBase (k+1+1) true) m
    dsimp only [e] at h
    rw [wordSplit,paritySplit,paritySplit] at h
    change profile (wordSet transformedRealisation xl ×ˢ wordSet transformedRealisation xr)
      (graphMask (strongProd (strongPower G5 (k+1)) (strongPower G5 1))
        (evenProduct (paritySet evenBase oddBase (k+1) false) (paritySet evenBase oddBase (k+1) true)
          (paritySet evenBase oddBase 1 false) (paritySet evenBase oddBase 1 true))
        (oddProduct (paritySet evenBase oddBase (k+1) false) (paritySet evenBase oddBase (k+1) true)
          (paritySet evenBase oddBase 1 false) (paritySet evenBase oddBase 1 true))) m = _ at h
    rw [← h,graphProfileProduct]
    have hl : profile (wordSet transformedRealisation xl)
        (graphMask (strongPower G5 (k+1)) (paritySet evenBase oddBase (k+1) false)
          (paritySet evenBase oddBase (k+1) true)) = (SideNumeric.rowProfile k xl).get :=
      funext (ih xl)
    have hr : profile (wordSet transformedRealisation xr)
        (graphMask (strongPower G5 1) (paritySet evenBase oddBase 1 false)
          (paritySet evenBase oddBase 1 true)) = (SideNumeric.histograms (xr 0)).get :=
      funext (oneHist xr)
    rw [hl,hr]
    exact (Counts.get_mul (SideNumeric.rowProfile k xl) (SideNumeric.histograms (xr 0)) m).symm

theorem rowFarCard (k : Nat) (x : Fin (k+1) → Fin 88) :
    (far (strongPower G5 (k+1)) (wordSet transformedRealisation x)
      (paritySet evenBase oddBase (k+1) false)).card = (SideNumeric.rowProfile k x).avoid := by
  change ((wordSet transformedRealisation x).filter
    (fun y => (graphMask (strongPower G5 (k+1))
      (paritySet evenBase oddBase (k+1) false) (paritySet evenBase oddBase (k+1) true) y).1 = false)).card = _
  rw [cardAvoidEven,rowHist,rowHist]
  rfl

/-- The sum over disjoint physical rectangles, not just the list of counts. -/
theorem codeFarCard (k : Nat) (K : ShannonBounds.Code (Fin 88) FalsifaiC7.X002.separation (k+1)) :
    (far (strongPower G5 (k+1)) (codeSet transformedRealisation K)
      (paritySet evenBase oddBase (k+1) false)).card =
        ∑ x ∈ K.C, (SideNumeric.rowProfile k x).avoid := by
  let N := paritySet evenBase oddBase (k+1) false
  have hd : ∀ x ∈ K.C, ∀ y ∈ K.C, x ≠ y →
      Disjoint (far (strongPower G5 (k+1)) (wordSet transformedRealisation x) N)
        (far (strongPower G5 (k+1)) (wordSet transformedRealisation y) N) := by
    intro x hx y hy hn
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact sep_wordSet transformedRealisation (K.hsep x hx y hy hn)
      z (Finset.mem_filter.mp hz).1 z (Finset.mem_filter.mp hz').1 (Or.inl rfl)
  change ((K.C.biUnion (wordSet transformedRealisation)).filter
      (fun x => hit (strongPower G5 (k+1)) N x = false)).card = _
  rw [Finset.filter_biUnion]
  change (K.C.biUnion (fun a => far (strongPower G5 (k+1))
    (wordSet transformedRealisation a) N)).card = _
  rw [Finset.card_biUnion hd]
  exact Finset.sum_congr rfl (fun x _ => rowFarCard k x)

#print axioms numericSizes
#print axioms numericHist
#print axioms transformedRealisation
#print axioms rowHist
#print axioms codeFarCard
end FalsifaiC7.X002.Physical
