/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT.
   Geometry-to-arithmetic parity bridge. Uses the actual BPZ strong powers,
   the physical transformed factors, and the disjoint-rectangle theorem.
   No enumeration of the exponentially large side set is required. -/
import FalsifaiC7.FactorMasks
import ShannonBounds.Flatten
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

namespace FalsifaiC7.PhysicalParity
open ShannonBounds SimpleGraph FalsifaiC7.Parity FalsifaiC7.FactorMasks
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

section ParitySets
variable {V : Type*} [Fintype V] [DecidableEq V]

def parityValue {k : Nat} (t : Fin k → Bool) : Nat :=
  (∑ i, (t i).toNat) % 2

theorem parityValue_lt {k : Nat} (t : Fin k → Bool) : parityValue t < 2 :=
  Nat.mod_lt _ (by decide)

theorem parityValue_append {m n : Nat} (t : Fin m → Bool) (u : Fin n → Bool) :
    parityValue (Fin.append t u) = (parityValue t + parityValue u) % 2 := by
  unfold parityValue
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  omega

theorem parityValue_one (t : Fin 1 → Bool) : parityValue t = (t 0).toNat := by
  simp only [parityValue,Fin.sum_univ_one]
  cases t 0 <;> decide

def parityBit {k : Nat} (t : Fin k → Bool) : Bool := decide (parityValue t = 1)

theorem parityBit_value {k : Nat} (t : Fin k → Bool) :
    (parityBit t).toNat = parityValue t := by
  have h := parityValue_lt t
  by_cases he : parityValue t = 1
  · simp [parityBit,he]
  · have hz : parityValue t = 0 := by omega
    simp [parityBit,hz]

/-- A tuple belongs to the parity class if a choice of the base even/odd
    families realizes it and the chosen bits have the specified total parity. -/
def paritySet (E O : Finset V) (k : Nat) (b : Bool) : Finset (Fin k → V) :=
  Finset.univ.filter (fun x => ∃ t : Fin k → Bool,
    parityValue t = b.toNat ∧ ∀ i, x i ∈ if t i then O else E)

theorem memParity (E O : Finset V) {k : Nat} (b : Bool) (x : Fin k → V) :
    x ∈ paritySet E O k b ↔ ∃ t : Fin k → Bool,
      parityValue t = b.toNat ∧ ∀ i, x i ∈ if t i then O else E := by
  simp [paritySet]

theorem memParityAppend (E O : Finset V) {m n : Nat}
    (x : Fin m → V) (y : Fin n → V) (b : Bool) :
    Fin.append x y ∈ paritySet E O (m+n) b ↔
      ∃ a c : Bool, (a.toNat+c.toNat)%2 = b.toNat ∧
        x ∈ paritySet E O m a ∧ y ∈ paritySet E O n c := by
  constructor
  · intro h
    obtain ⟨t,ht,hm⟩ := (memParity E O b _).mp h
    let t₁ : Fin m → Bool := fun i => t (Fin.castAdd n i)
    let t₂ : Fin n → Bool := fun i => t (Fin.natAdd m i)
    have he : Fin.append t₁ t₂ = t := Fin.append_castAdd_natAdd
    refine ⟨parityBit t₁,parityBit t₂,?_,?_,?_⟩
    · rw [parityBit_value,parityBit_value,← parityValue_append,he,ht]
    · apply (memParity E O _ _).mpr
      refine ⟨t₁,(parityBit_value t₁).symm,?_⟩
      intro i
      simpa only [Fin.append_left,t₁] using hm (Fin.castAdd n i)
    · apply (memParity E O _ _).mpr
      refine ⟨t₂,(parityBit_value t₂).symm,?_⟩
      intro i
      simpa only [Fin.append_right,t₂] using hm (Fin.natAdd m i)
  · rintro ⟨a,c,hp,hx,hy⟩
    obtain ⟨t,ht,hm⟩ := (memParity E O a x).mp hx
    obtain ⟨u,hu,hn⟩ := (memParity E O c y).mp hy
    apply (memParity E O b _).mpr
    refine ⟨Fin.append t u,by rw [parityValue_append,ht,hu,hp],?_⟩
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hm i
    | right i => simpa only [Fin.append_right] using hn i

def parityProduct {m n : Nat} (E O : Finset V) (b : Bool) :
    Finset ((Fin m → V) × (Fin n → V)) :=
  if b then oddProduct (paritySet E O m false) (paritySet E O m true)
      (paritySet E O n false) (paritySet E O n true)
  else evenProduct (paritySet E O m false) (paritySet E O m true)
      (paritySet E O n false) (paritySet E O n true)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Splitting the actual graph power produces exactly the parity-product sets,
    including the correct order of the two blocks. -/
theorem paritySplit (E O : Finset V) (m n : Nat) (b : Bool) :
    (paritySet E O (m+n) b).image (strongPower_add_iso G m n) =
      parityProduct (m := m) (n := n) E O b := by
  ext p
  rcases p with ⟨x,y⟩
  have he : (x,y) ∈ (paritySet E O (m+n) b).image (strongPower_add_iso G m n) ↔
      Fin.append x y ∈ paritySet E O (m+n) b := by
    constructor
    · intro h
      obtain ⟨z,hz,hp⟩ := Finset.mem_image.mp h
      have hx : (fun i : Fin m => z (Fin.castAdd n i)) = x := congrArg Prod.fst hp
      have hy : (fun j : Fin n => z (Fin.natAdd m j)) = y := congrArg Prod.snd hp
      have hsplit : Fin.append (fun i : Fin m => z (Fin.castAdd n i))
          (fun j : Fin n => z (Fin.natAdd m j)) = z :=
        Fin.append_castAdd_natAdd
      have hh : z = Fin.append x y := by
        calc
          z = Fin.append (fun i : Fin m => z (Fin.castAdd n i))
              (fun j : Fin n => z (Fin.natAdd m j)) := hsplit.symm
          _ = Fin.append x y := by rw [hx,hy]
      simpa only [hh] using hz
    · intro h
      refine Finset.mem_image.mpr ⟨Fin.append x y,h,?_⟩
      change ((fun i => Fin.append x y (Fin.castAdd n i)),
        (fun j => Fin.append x y (Fin.natAdd m j))) = (x,y)
      simp
  rw [he,memParityAppend]
  constructor
  · rintro ⟨a,c,hp,hx,hy⟩
    cases b <;> cases a <;> cases c <;>
      simp_all [parityProduct,evenProduct,oddProduct,Finset.mem_union,Finset.mem_product]
  · intro h
    cases b
    · simp only [parityProduct,Bool.false_eq_true,if_false,evenProduct,
        Finset.mem_union,Finset.mem_product] at h
      rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨false,false,by decide,hx,hy⟩
      · exact ⟨true,true,by decide,hx,hy⟩
    · simp only [parityProduct,if_true,oddProduct,Finset.mem_union,Finset.mem_product] at h
      rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨false,true,by decide,hx,hy⟩
      · exact ⟨true,false,by decide,hx,hy⟩

theorem parityOne (E O : Finset V) (b : Bool) :
    (paritySet E O 1 b).image (strongPower_one_iso G) = if b then O else E := by
  ext x
  constructor
  · intro h
    obtain ⟨z,hz,hx⟩ := Finset.mem_image.mp h
    obtain ⟨t,ht,hm⟩ := (memParity E O b z).mp hz
    rw [parityValue_one] at ht
    have hb : t 0 = b := by cases ht₀ : t 0 <;> cases b <;> simp_all
    change z 0 = x at hx
    simpa only [hb,hx] using hm 0
  · intro hx
    refine Finset.mem_image.mpr ⟨fun _ => x,?_ ,rfl⟩
    apply (memParity E O b _).mpr
    refine ⟨fun _ => b,?_ ,fun i => hx⟩
    exact parityValue_one _

end ParitySets

section Transport
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : SimpleGraph W} [DecidableRel H.Adj]

theorem conflictIso (e : G ≃g H) (x y : V) :
    conflict H (e x) (e y) ↔ conflict G x y := by
  constructor
  · rintro (he | ha)
    · exact Or.inl (e.injective he)
    · exact Or.inr (e.map_rel_iff.mp ha)
  · rintro (he | ha)
    · exact Or.inl (congrArg e he)
    · exact Or.inr (e.map_rel_iff.mpr ha)

theorem hitImage (e : G ≃g H) (S : Finset V) (x : V) :
    hit H (S.image e) (e x) = hit G S x := by
  apply bool_eq_of_iff
  simp only [hit_iff,Finset.mem_image]
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,hc⟩
    exact ⟨z,hz,(conflictIso e x z).mp hc⟩
  · rintro ⟨y,hy,hc⟩
    exact ⟨e y,⟨y,hy,rfl⟩,(conflictIso e x y).mpr hc⟩

theorem maskImage (e : G ≃g H) (E O : Finset V) (x : V) :
    graphMask H (E.image e) (O.image e) (e x) = graphMask G E O x := by
  simp [graphMask,hitImage]

theorem bucketImage (e : G ≃g H) (S E O : Finset V) (m : Mask) :
    bucket (S.image e) (graphMask H (E.image e) (O.image e)) m =
      (bucket S (graphMask G E O) m).image e := by
  ext y
  simp only [bucket,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hm⟩
    exact ⟨x,⟨hx,by simpa only [maskImage] using hm⟩,rfl⟩
  · rintro ⟨x,⟨hx,hm⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,by simpa only [maskImage] using hm⟩

theorem profileImage (e : G ≃g H) (S E O : Finset V) (m : Mask) :
    profile (S.image e) (graphMask H (E.image e) (O.image e)) m =
      profile S (graphMask G E O) m := by
  unfold profile
  rw [bucketImage,Finset.card_image_of_injective _ e.injective]

theorem farImage (e : G ≃g H) (S N : Finset V) :
    far H (S.image e) (N.image e) = (far G S N).image e := by
  ext y
  simp only [far,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hm⟩
    exact ⟨x,⟨hx,by simpa only [hitImage] using hm⟩,rfl⟩
  · rintro ⟨x,⟨hx,hm⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,by simpa only [hitImage] using hm⟩
end Transport

section WordProducts
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A : Type*} [Fintype A] {sep : A → A → Bool}

theorem wordSplit (R : Realisation A sep G) {m n : Nat} (x : Fin (m+n) → A) :
    (wordSet R x).image (strongPower_add_iso G m n) =
      wordSet R (fun i => x (Fin.castAdd n i)) ×ˢ
      wordSet R (fun i => x (Fin.natAdd m i)) := by
  ext p
  rcases p with ⟨u,v⟩
  constructor
  · intro h
    obtain ⟨z,hz,hp⟩ := Finset.mem_image.mp h
    have h₁ : (fun i : Fin m => z (Fin.castAdd n i)) = u := congrArg Prod.fst hp
    have h₂ : (fun i : Fin n => z (Fin.natAdd m i)) = v := congrArg Prod.snd hp
    simp only [wordSet,Fintype.mem_piFinset] at hz
    apply Finset.mem_product.mpr
    constructor
    · simp only [wordSet,Fintype.mem_piFinset]
      intro i
      rw [← h₁]
      exact hz (Fin.castAdd n i)
    · simp only [wordSet,Fintype.mem_piFinset]
      intro i
      rw [← h₂]
      exact hz (Fin.natAdd m i)
  · intro h
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    simp only [wordSet,Fintype.mem_piFinset] at h₁ h₂
    refine Finset.mem_image.mpr ⟨Fin.append u v,?_,?_⟩
    · simp only [wordSet,Fintype.mem_piFinset]
      intro i
      induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using h₁ i
      | right i => simpa only [Fin.append_right] using h₂ i
    · change ((fun i => Fin.append u v (Fin.castAdd n i)),
        (fun j => Fin.append u v (Fin.natAdd m j))) = (u,v)
      simp

theorem wordOne (R : Realisation A sep G) (x : Fin 1 → A) :
    (wordSet R x).image (strongPower_one_iso G) = R.P (x 0) := by
  ext y
  constructor
  · intro h
    obtain ⟨z,hz,hp⟩ := Finset.mem_image.mp h
    simp only [wordSet,Fintype.mem_piFinset] at hz
    change z 0 = y at hp
    simpa only [hp] using hz 0
  · intro h
    refine Finset.mem_image.mpr ⟨fun _ => y,?_,rfl⟩
    simp only [wordSet,Fintype.mem_piFinset]
    intro i
    simpa only [Fin.eq_zero i] using h
end WordProducts

/-- Same four-state convolution, now indexed by the actual finite row. A
    positive-length induction peels off the final coordinate. -/
def rowProfile : (k : Nat) → (Fin (k+1) → Fin 21) → Counts
  | 0,x => expected (x 0)
  | k+1,x => (rowProfile k (fun i => x (Fin.castAdd 1 i))).mul
      (expected (x (Fin.natAdd (k+1) (0 : Fin 1))))

theorem oneHist (x : Fin 1 → Fin 21) (m : Mask) :
    profile (wordSet transformedRealisation x)
      (graphMask (strongPower G5 1) (paritySet evenBase oddBase 1 false)
        (paritySet evenBase oddBase 1 true)) m = (expected (x 0)).get m := by
  have h := profileImage (strongPower_one_iso G5) (wordSet transformedRealisation x)
    (paritySet evenBase oddBase 1 false) (paritySet evenBase oddBase 1 true) m
  rw [wordOne,parityOne,parityOne] at h
  change profile (transformedFactorSet (x 0)) (graphMask G5 evenBase oddBase) m = _ at h
  rw [← h]
  exact histMatches _ _

theorem rowHist (k : Nat) (x : Fin (k+1) → Fin 21) (m : Mask) :
    profile (wordSet transformedRealisation x)
      (graphMask (strongPower G5 (k+1)) (paritySet evenBase oddBase (k+1) false)
        (paritySet evenBase oddBase (k+1) true)) m = (rowProfile k x).get m := by
  induction k generalizing m with
  | zero => exact oneHist x m
  | succ k ih =>
    let e := strongPower_add_iso G5 (k+1) 1
    let xl : Fin (k+1) → Fin 21 := fun i => x (Fin.castAdd 1 i)
    let xr : Fin 1 → Fin 21 := fun i => x (Fin.natAdd (k+1) i)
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
          (paritySet evenBase oddBase (k+1) true)) = (rowProfile k xl).get :=
      funext (ih xl)
    have hr : profile (wordSet transformedRealisation xr)
        (graphMask (strongPower G5 1) (paritySet evenBase oddBase 1 false)
          (paritySet evenBase oddBase 1 true)) = (expected (xr 0)).get :=
      funext (oneHist xr)
    rw [hl,hr]
    exact (Counts.get_mul (rowProfile k xl) (expected (xr 0)) m).symm

theorem rowFarCard (k : Nat) (x : Fin (k+1) → Fin 21) :
    (far (strongPower G5 (k+1)) (wordSet transformedRealisation x)
      (paritySet evenBase oddBase (k+1) false)).card = (rowProfile k x).avoid := by
  change ((wordSet transformedRealisation x).filter
    (fun y => (graphMask (strongPower G5 (k+1))
      (paritySet evenBase oddBase (k+1) false) (paritySet evenBase oddBase (k+1) true) y).1 = false)).card = _
  rw [cardAvoidEven,rowHist,rowHist]
  rfl

/-- The sum over disjoint physical rectangles, not just the list of counts. -/
theorem codeFarCard (k : Nat) (K : ShannonBounds.Code (Fin 21) FalsifaiC7.Factors.separation (k+1)) :
    (far (strongPower G5 (k+1)) (codeSet transformedRealisation K)
      (paritySet evenBase oddBase (k+1) false)).card =
        ∑ x ∈ K.C, (rowProfile k x).avoid := by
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

#print axioms paritySplit
#print axioms profileImage
#print axioms rowHist
#print axioms codeFarCard
end FalsifaiC7.PhysicalParity
