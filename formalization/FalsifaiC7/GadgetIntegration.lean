/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT.
   Physical heterogeneous product construction, building on BPZ and the
   LVfa/Tandon fibre table. No finite graph separation is assumed beyond
   the actual input Realisation proofs and side-code independence. -/
import FalsifaiC7.MixedProduct
import FalsifaiC7.Parity
import ShannonBounds.Flatten

namespace FalsifaiC7.Gadget
open ShannonBounds SimpleGraph Letter FalsifaiC7.Parity
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : SimpleGraph W} [DecidableRel H.Adj]

abbrev Seven (G : SimpleGraph V) [DecidableRel G.Adj] :=
  Realisation Letter Letter.sep G

theorem sepSymm {P Q : Finset V} (h : Sep G P Q) : Sep G Q P :=
  fun x hx y hy hc => h y hy x hx (conflict_symm hc)

theorem sepUnionLeft {P Q T : Finset V} (hp : Sep G P T) (hq : Sep G Q T) :
    Sep G (P ∪ Q) T := by
  intro x hx y hy hc
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hp x hx y hy hc
  · exact hq x hx y hy hc

theorem indepUnion {P Q : Finset V} (hp : G.IsIndepSet ↑P) (hq : G.IsIndepSet ↑Q)
    (hs : Sep G P Q) : G.IsIndepSet ↑(P ∪ Q) := by
  intro x hx y hy hn ha
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy
  · exact hp hx hy hn ha
  · exact hs x hx y hy (Or.inr ha)
  · exact hs y hy x hx (Or.inr ha.symm)
  · exact hq hx hy hn ha

/-- The own-side choice is the union of the three auxiliary families. -/
def own (R : Seven G) : Finset V := R.P .N ∪ (R.P .A ∪ R.P .D)

theorem ownIndependent (R : Seven G) : G.IsIndepSet ↑(own R) := by
  apply indepUnion (R.hindep .N)
  · exact indepUnion (R.hindep .A) (R.hindep .D) (R.hsep .A .D rfl)
  · exact sepSymm (sepUnionLeft (R.hsep .A .N rfl) (R.hsep .D .N rfl))

def near (S N : Finset V) : Finset V := S.filter (fun x => hit G N x = true)

theorem farIndependent {S N : Finset V} (hs : G.IsIndepSet ↑S) :
    G.IsIndepSet ↑(far G S N) :=
  fun _ hx _ hy hn ha => hs (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hn ha

theorem nearIndependent {S N : Finset V} (hs : G.IsIndepSet ↑S) :
    G.IsIndepSet ↑(near (G := G) S N) :=
  fun _ hx _ hy hn ha => hs (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hn ha

theorem farNear (S N : Finset V) (hs : G.IsIndepSet ↑S) :
    Sep G (far G S N) (near (G := G) S N) := by
  intro x hx y hy hc
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  have he := eq_of_conflict_of_indep hs hx'.1 hy'.1 hc
  have hfalse := hx'.2
  rw [he, hy'.2] at hfalse
  contradiction

theorem nearCard (S N : Finset V) :
    (near (G := G) S N).card = S.card - (far G S N).card := by
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => hit G N x = true)
  have he : S.filter (fun x => ¬ hit G N x = true) = far G S N := by
    ext x
    cases hh : hit G N x <;> simp [far,hh]
  rw [he] at h
  change (near (G := G) S N).card + (far G S N).card = S.card at h
  omega

theorem hitSelf {N : Finset V} {x : V} (h : x ∈ N) : hit G N x = true :=
  (hit_iff G N x).mpr ⟨x,h,Or.inl rfl⟩

theorem hitFalseOfSep {P Q : Finset V} (h : Sep G P Q) {x : V}
    (hx : x ∈ P) : hit G Q x = false := by
  cases he : hit G Q x with
  | false => rfl
  | true =>
    obtain ⟨y,hy,hc⟩ := (hit_iff G Q x).mp he
    exact (h x hx y hy hc).elim

theorem ownFar (R : Seven G) :
    far G (own R) (R.P .N) = R.P .A ∪ R.P .D := by
  ext x
  simp only [far, own, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hx,hf⟩
    rcases hx with hn | had
    · rw [hitSelf hn] at hf
      contradiction
    · exact had
  · intro h
    refine ⟨Or.inr h,?_⟩
    rcases h with ha | hd
    · exact hitFalseOfSep (R.hsep .A .N rfl) ha
    · exact hitFalseOfSep (R.hsep .D .N rfl) hd

theorem ownNear (R : Seven G) :
    near (G := G) (own R) (R.P .N) = R.P .N := by
  ext x
  simp only [near,own,Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨hn | ha | hd, hh⟩
    · exact hn
    · rw [hitFalseOfSep (R.hsep .A .N rfl) ha] at hh
      contradiction
    · rw [hitFalseOfSep (R.hsep .D .N rfl) hd] at hh
      contradiction
  · intro hn
    exact ⟨Or.inl hn,hitSelf hn⟩

theorem ownCard (R : Seven G) : (own R).card = R.w .N + R.w .A + R.w .D := by
  have had : Disjoint (R.P .A) (R.P .D) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact R.hsep .A .D rfl x hx x hy (Or.inl rfl)
  have hnad : Disjoint (R.P .N) (R.P .A ∪ R.P .D) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_union.mp hy with ha | hd
    · exact R.hsep .N .A rfl x hx x ha (Or.inl rfl)
    · exact R.hsep .N .D rfl x hx x hd (Or.inl rfl)
  rw [own, Finset.card_union_of_disjoint hnad, Finset.card_union_of_disjoint had]
  simp only [Realisation.w]
  omega

theorem ownFarCard (R : Seven G) : (far G (own R) (R.P .N)).card = R.w .A + R.w .D := by
  rw [ownFar]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro x hx hy
  exact R.hsep .A .D rfl x hx x hy (Or.inl rfl)

/-- Frame equality is equality of actual sets, not merely equal sizes. -/
def fixed : Letter → Bool
  | .B | .O | .H | .V => true
  | _ => false

def Frame (L S : Seven G) : Prop :=
  ∀ a : Letter, fixed a = true → L.P a = S.P a

theorem frameRefl (L : Seven G) : Frame L L := fun _ _ => rfl

theorem frameSymm {L S : Seven G} (h : Frame L S) : Frame S L :=
  fun a ha => (h a ha).symm

theorem frameSep (L S : Seven G) (hf : Frame L S) (a b : Letter)
    (hab : Letter.sep a b = true) (h : fixed a = true ∨ fixed b = true) :
    Sep G (L.P a) (S.P b) := by
  rcases h with ha | hb
  · rw [hf a ha]
    exact S.hsep a b hab
  · rw [← hf b hb]
    exact L.hsep a b hab

def flipLetter : Letter → Letter
  | .A => .D | .D => .A | .H => .V | .V => .H
  | a => a

theorem flipSep (a b : Letter) :
    Letter.sep (flipLetter a) (flipLetter b) = Letter.sep a b := by
  cases a <;> cases b <;> rfl

theorem flipFixed (a : Letter) : fixed (flipLetter a) = fixed a := by
  cases a <;> rfl

def flip (L : Seven G) : Seven G where
  P a := L.P (flipLetter a)
  hindep a := L.hindep (flipLetter a)
  hsep a b h := L.hsep _ _ (by simpa only [flipSep] using h)

theorem flipFrame {L S : Seven G} (h : Frame L S) : Frame (flip L) (flip S) := by
  intro a ha
  exact h (flipLetter a) (by simpa only [flipFixed] using ha)

theorem flipTwicePoints (L : Seven G) (a : Letter) : (flip (flip L)).P a = L.P a := by
  cases a <;> rfl

/-- The actual fourteen left families needed for the mixed product. -/
def leftSets (L S : Seven G) (JH JV : Finset V) : Fin 14 → Finset V :=
  ![L.P .B,L.P .N,L.P .A,L.P .D,L.P .O,L.P .H,L.P .V,
    S.P .N,S.P .A,S.P .D,far G JH (L.P .N),near (G := G) JH (L.P .N),
    far G JV (L.P .N),near (G := G) JV (L.P .N)]

theorem leftIndep (L S : Seven G) (JH JV : Finset V)
    (hH : G.IsIndepSet ↑JH) (hV : G.IsIndepSet ↑JV)
    (i : Fin 14) : G.IsIndepSet ↑(leftSets L S JH JV i) := by
  fin_cases i
  · exact L.hindep .B
  · exact L.hindep .N
  · exact L.hindep .A
  · exact L.hindep .D
  · exact L.hindep .O
  · exact L.hindep .H
  · exact L.hindep .V
  · exact S.hindep .N
  · exact S.hindep .A
  · exact S.hindep .D
  · exact farIndependent hH
  · exact nearIndependent hH
  · exact farIndependent hV
  · exact nearIndependent hV

theorem leftSound (L S : Seven G) (hf : Frame L S) (JH JV : Finset V)
    (hH : G.IsIndepSet ↑JH) (hV : G.IsIndepSet ↑JV)
    (i j : Fin 14) (hab : Mixed.leftSep i j = true) :
    Sep G (leftSets L S JH JV i) (leftSets L S JH JV j) := by
  have h0_4 : Sep G (leftSets L S JH JV 0) (leftSets L S JH JV 4) := by
    exact L.hsep .B .O rfl
  have h0_5 : Sep G (leftSets L S JH JV 0) (leftSets L S JH JV 5) := by
    exact L.hsep .B .H rfl
  have h0_6 : Sep G (leftSets L S JH JV 0) (leftSets L S JH JV 6) := by
    exact L.hsep .B .V rfl
  have h1_10 : Sep G (leftSets L S JH JV 1) (leftSets L S JH JV 10) := by
    exact sepSymm (farSeparated G JH (L.P .N))
  have h1_12 : Sep G (leftSets L S JH JV 1) (leftSets L S JH JV 12) := by
    exact sepSymm (farSeparated G JV (L.P .N))
  have h1_2 : Sep G (leftSets L S JH JV 1) (leftSets L S JH JV 2) := by
    exact L.hsep .N .A rfl
  have h1_3 : Sep G (leftSets L S JH JV 1) (leftSets L S JH JV 3) := by
    exact L.hsep .N .D rfl
  have h1_5 : Sep G (leftSets L S JH JV 1) (leftSets L S JH JV 5) := by
    exact L.hsep .N .H rfl
  have h1_6 : Sep G (leftSets L S JH JV 1) (leftSets L S JH JV 6) := by
    exact L.hsep .N .V rfl
  have h10_11 : Sep G (leftSets L S JH JV 10) (leftSets L S JH JV 11) := by
    exact farNear JH (L.P .N) hH
  have h12_13 : Sep G (leftSets L S JH JV 12) (leftSets L S JH JV 13) := by
    exact farNear JV (L.P .N) hV
  have h2_3 : Sep G (leftSets L S JH JV 2) (leftSets L S JH JV 3) := by
    exact L.hsep .A .D rfl
  have h2_5 : Sep G (leftSets L S JH JV 2) (leftSets L S JH JV 5) := by
    exact L.hsep .A .H rfl
  have h3_6 : Sep G (leftSets L S JH JV 3) (leftSets L S JH JV 6) := by
    exact L.hsep .D .V rfl
  have h4_7 : Sep G (leftSets L S JH JV 4) (leftSets L S JH JV 7) := by
    change Sep G (L.P .O) (S.P .N)
    rw [hf .O rfl]
    exact S.hsep .O .N rfl
  have h5_7 : Sep G (leftSets L S JH JV 5) (leftSets L S JH JV 7) := by
    change Sep G (L.P .H) (S.P .N)
    rw [hf .H rfl]
    exact S.hsep .H .N rfl
  have h5_8 : Sep G (leftSets L S JH JV 5) (leftSets L S JH JV 8) := by
    change Sep G (L.P .H) (S.P .A)
    rw [hf .H rfl]
    exact S.hsep .H .A rfl
  have h6_7 : Sep G (leftSets L S JH JV 6) (leftSets L S JH JV 7) := by
    change Sep G (L.P .V) (S.P .N)
    rw [hf .V rfl]
    exact S.hsep .V .N rfl
  have h6_9 : Sep G (leftSets L S JH JV 6) (leftSets L S JH JV 9) := by
    change Sep G (L.P .V) (S.P .D)
    rw [hf .V rfl]
    exact S.hsep .V .D rfl
  have h7_8 : Sep G (leftSets L S JH JV 7) (leftSets L S JH JV 8) := by
    exact S.hsep .N .A rfl
  have h7_9 : Sep G (leftSets L S JH JV 7) (leftSets L S JH JV 9) := by
    exact S.hsep .N .D rfl
  have h8_9 : Sep G (leftSets L S JH JV 8) (leftSets L S JH JV 9) := by
    exact S.hsep .A .D rfl
  fin_cases i <;> fin_cases j <;> try (exfalso; exact Bool.false_ne_true hab)
  all_goals first
    | exact h0_4
    | exact sepSymm h0_4
    | exact h0_5
    | exact sepSymm h0_5
    | exact h0_6
    | exact sepSymm h0_6
    | exact h1_10
    | exact sepSymm h1_10
    | exact h1_12
    | exact sepSymm h1_12
    | exact h1_2
    | exact sepSymm h1_2
    | exact h1_3
    | exact sepSymm h1_3
    | exact h1_5
    | exact sepSymm h1_5
    | exact h1_6
    | exact sepSymm h1_6
    | exact h10_11
    | exact sepSymm h10_11
    | exact h12_13
    | exact sepSymm h12_13
    | exact h2_3
    | exact sepSymm h2_3
    | exact h2_5
    | exact sepSymm h2_5
    | exact h3_6
    | exact sepSymm h3_6
    | exact h4_7
    | exact sepSymm h4_7
    | exact h5_7
    | exact sepSymm h5_7
    | exact h5_8
    | exact sepSymm h5_8
    | exact h6_7
    | exact sepSymm h6_7
    | exact h6_9
    | exact sepSymm h6_9
    | exact h7_8
    | exact sepSymm h7_8
    | exact h7_9
    | exact sepSymm h7_9
    | exact h8_9
    | exact sepSymm h8_9

def leftRealisation (L S : Seven G) (hf : Frame L S) (JH JV : Finset V)
    (hH : G.IsIndepSet ↑JH) (hV : G.IsIndepSet ↑JV) :
    Realisation (Fin 14) Mixed.leftSep G where
  P := leftSets L S JH JV
  hindep := leftIndep L S JH JV hH hV
  hsep := leftSound L S hf JH JV hH hV

/-- A side is an actual independent set, never just a pair of cardinalities. -/
structure Side (L : Seven G) where
  points : Finset V
  independent : G.IsIndepSet ↑points

def Side.j {L : Seven G} (J : Side L) : Nat := J.points.card
def Side.q {L : Seven G} (J : Side L) : Nat := (far G J.points (L.P .N)).card

def ownSide (L : Seven G) : Side L := ⟨own L,ownIndependent L⟩

theorem ownSide_j (L : Seven G) : (ownSide L).j = L.w .N + L.w .A + L.w .D := ownCard L
theorem ownSide_q (L : Seven G) : (ownSide L).q = L.w .A + L.w .D := ownFarCard L

def mixed (L S : Seven G) (R : Seven H) (hf : Frame L S) (JH JV : Side L) :
    Seven (strongProd G H) :=
  Mixed.assemble (leftRealisation L S hf JH.points JV.points JH.independent JV.independent) R

theorem mixedN (L S : Seven G) (R : Seven H) (hf : Frame L S) (JH JV : Side L) :
    (mixed L S R hf JH JV).P .N =
      (S.P .N ×ˢ R.P .N) ∪
        ((far G JH.points (L.P .N) ×ˢ R.P .D) ∪
          (far G JV.points (L.P .N) ×ˢ R.P .A)) := by
  simp [mixed,Mixed.assemble,Mixed.family,Mixed.table,Mixed.piece,leftRealisation,leftSets]

theorem mixedA (L S : Seven G) (R : Seven H) (hf : Frame L S) (JH JV : Side L) :
    (mixed L S R hf JH JV).P .A =
      (S.P .A ×ˢ R.P .N) ∪ (near (G := G) JH.points (L.P .N) ×ˢ R.P .D) := by
  simp [mixed,Mixed.assemble,Mixed.family,Mixed.table,Mixed.piece,leftRealisation,leftSets]

theorem mixedD (L S : Seven G) (R : Seven H) (hf : Frame L S) (JH JV : Side L) :
    (mixed L S R hf JH JV).P .D =
      (S.P .D ×ˢ R.P .N) ∪ (near (G := G) JV.points (L.P .N) ×ˢ R.P .A) := by
  simp [mixed,Mixed.assemble,Mixed.family,Mixed.table,Mixed.piece,leftRealisation,leftSets]

theorem fixedPieces : ∀ a : Letter, fixed a = true →
    ∀ p ∈ Mixed.table a, p.1.val < 7 := by decide

theorem mixedFrame (L S T : Seven G) (R : Seven H) (hs : Frame L S) (ht : Frame L T)
    (JH JV KH KV : Side L) :
    Frame (mixed L S R hs JH JV) (mixed L T R ht KH KV) := by
  intro a ha
  change (Mixed.table a).biUnion _ = (Mixed.table a).biUnion _
  apply Finset.biUnion_congr rfl
  intro p hp
  have h := fixedPieces a ha p hp
  rcases p with ⟨i,b⟩
  fin_cases i <;> simp [Mixed.piece,leftRealisation,leftSets] at h ⊢

/-- Each mixed count is the exact disjoint-fibre sum, expressed using the
    verified physical side cardinalities and near/far partition. -/
def mixedWeights (l s r : Letter → Nat) (jh qh jv qv : Nat) : Letter → Nat
  | .B => l .B*r .B + l .H*r .D + l .V*r .A + l .D*r .V + l .A*r .H
  | .N => s .N*r .N + qh*r .D + qv*r .A
  | .A => s .A*r .N + (jh-qh)*r .D
  | .D => s .D*r .N + (jv-qv)*r .A
  | .O => l .O*r .N + l .N*r .O
  | .H => l .H*r .N + l .N*r .V
  | .V => l .V*r .N + l .N*r .H

theorem mixedWeight (L S : Seven G) (R : Seven H) (hf : Frame L S) (JH JV : Side L)
    (a : Letter) :
    (mixed L S R hf JH JV).w a =
      mixedWeights L.w S.w R.w JH.j JH.q JV.j JV.q a := by
  change (Mixed.family _ R a).card = _
  rw [Mixed.familyCard]
  cases a <;>
    simp [mixedWeights,Mixed.table,Realisation.w,leftRealisation,leftSets,Side.j,Side.q,nearCard] <;>
    ac_rfl

/-- Binary ordinary product = the mixed construction using own sides. -/
def ordinary (L : Seven G) (R : Seven H) : Seven (strongProd G H) :=
  mixed L L R (frameRefl L) (ownSide L) (ownSide L)

theorem ordinaryEven (L : Seven G) (R : Seven H) :
    (ordinary L R).P .N = evenProduct (L.P .N) (L.P .A ∪ L.P .D)
        (R.P .N) (R.P .A ∪ R.P .D) := by
  rw [ordinary,mixedN]
  change (L.P .N ×ˢ R.P .N) ∪ ((far G (own L) (L.P .N) ×ˢ R.P .D) ∪
    (far G (own L) (L.P .N) ×ˢ R.P .A)) = _
  rw [ownFar]
  ext x
  simp [evenProduct,Finset.mem_union,Finset.mem_product]
  tauto

theorem ordinaryOdd (L : Seven G) (R : Seven H) :
    (ordinary L R).P .A ∪ (ordinary L R).P .D =
      oddProduct (L.P .N) (L.P .A ∪ L.P .D) (R.P .N) (R.P .A ∪ R.P .D) := by
  rw [ordinary,mixedA,mixedD]
  change ((L.P .A ×ˢ R.P .N) ∪ (near (G := G) (own L) (L.P .N) ×ˢ R.P .D)) ∪
    ((L.P .D ×ˢ R.P .N) ∪ (near (G := G) (own L) (L.P .N) ×ˢ R.P .A)) = _
  rw [ownNear]
  ext x
  simp [oddProduct,Finset.mem_union,Finset.mem_product]
  tauto

theorem sepImage {P Q : Finset V} (e : G ≃g H) (h : Sep G P Q) :
    Sep H (P.image e) (Q.image e) := by
  intro x hx y hy hc
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  apply h u hu v hv
  rcases hc with he | ha
  · exact Or.inl (e.injective he)
  · exact Or.inr (e.map_rel_iff.mp ha)

theorem frameImage (e : G ≃g H) {L S : Seven G} (h : Frame L S) :
    Frame (L.mapIso e) (S.mapIso e) := by
  intro a ha
  change (L.P a).image e = (S.P a).image e
  rw [h a ha]

section Powers
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {F : SimpleGraph X} [DecidableRel F.Adj]

def mixedPower {m n : Nat} (L S : Seven (strongPower F m)) (R : Seven (strongPower F n))
    (hf : Frame L S) (JH JV : Side L) : Seven (strongPower F (m+n)) :=
  (mixed L S R hf JH JV).mapIso (strongPower_add_iso F m n).symm

theorem mixedPowerFrame {m n : Nat} (L S T : Seven (strongPower F m))
    (R : Seven (strongPower F n)) (hs : Frame L S) (ht : Frame L T) (JH JV KH KV : Side L) :
    Frame (mixedPower L S R hs JH JV) (mixedPower L T R ht KH KV) :=
  frameImage _ (mixedFrame L S T R hs ht JH JV KH KV)

theorem mixedPowerWeight {m n : Nat} (L S : Seven (strongPower F m))
    (R : Seven (strongPower F n)) (hf : Frame L S) (JH JV : Side L) (a : Letter) :
    (mixedPower L S R hf JH JV).w a = mixedWeights L.w S.w R.w JH.j JH.q JV.j JV.q a := by
  rw [mixedPower,Realisation.w_mapIso,mixedWeight]

end Powers

#print axioms leftSound
#print axioms mixedFrame
#print axioms mixedWeight
#print axioms ordinaryEven
#print axioms ordinaryOdd
#print axioms mixedPowerWeight
end FalsifaiC7.Gadget
