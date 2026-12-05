/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT.
   Actual base, ordinary-parity preservation and physical side-code
   transport. These are the interfaces consumed by the recursive DAG. -/
import FalsifaiC7.GadgetCross
import FalsifaiC7.TenSide
import ShannonBounds.CapC7

namespace FalsifaiC7.Assembly
open ShannonBounds SimpleGraph Letter FalsifaiC7.Gadget FalsifaiC7.Parity
open FalsifaiC7.PhysicalParity FalsifaiC7.FactorMasks FalsifaiC7.Factors
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

abbrev Block (k : Nat) := Seven (strongPower G5 k)

def baseIndex : Letter → Fin 21
  | .B => 0 | .N => 1 | .A => 2 | .D => 3 | .O => 4 | .H => 5 | .V => 6

theorem baseSep : ∀ a b : Letter, Letter.sep a b = true →
    separation (baseIndex a) (baseIndex b) = true := by decide

def baseRaw : Seven G5 where
  P a := factorSet (baseIndex a)
  hindep a := factorIndependent (baseIndex a)
  hsep a b h := crossSound _ _ (baseSep a b h)

def base : Block 1 := baseRaw.mapIso (strongPower_one_iso G5).symm

theorem baseWeight (a : Letter) : base.w a = expectedSizes (baseIndex a) := by
  rw [base,Realisation.w_mapIso]
  exact allSizes _

/-- The ordinary invariant identifies the actual neutral and nonneutral
    sets, not just their cardinalities. -/
def Ordinary {k : Nat} (L : Block k) : Prop :=
  L.P .N = paritySet evenBase oddBase k false ∧
  L.P .A ∪ L.P .D = paritySet evenBase oddBase k true

theorem imageInverse {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (S : Finset V) : (S.image e).image e.symm = S := by
  rw [Finset.image_image]
  simp [Function.comp_def]

theorem baseOrdinary : Ordinary base := by
  constructor
  · have h := parityOne G5 evenBase oddBase false
    change (paritySet evenBase oddBase 1 false).image (strongPower_one_iso G5) = factorSet 1 at h
    have hh := congrArg (fun S : Finset BaseC7.Code => S.image (strongPower_one_iso G5).symm) h
    change (factorSet 1).image (strongPower_one_iso G5).symm = paritySet evenBase oddBase 1 false
    rw [← h]
    exact imageInverse (strongPower_one_iso G5).toEquiv _
  · have h := parityOne G5 evenBase oddBase true
    change (paritySet evenBase oddBase 1 true).image (strongPower_one_iso G5) =
      factorSet 2 ∪ factorSet 3 at h
    change (factorSet 2).image (strongPower_one_iso G5).symm ∪
      (factorSet 3).image (strongPower_one_iso G5).symm = paritySet evenBase oddBase 1 true
    rw [← Finset.image_union,← h]
    exact imageInverse (strongPower_one_iso G5).toEquiv _

theorem flipOrdinary {k : Nat} (L : Block k) (h : Ordinary L) : Ordinary (flip L) := by
  constructor
  · exact h.1
  · change L.P .D ∪ L.P .A = _
    rw [Finset.union_comm]
    exact h.2

def ordinaryPower {m n : Nat} (L : Block m) (R : Block n) : Block (m+n) :=
  mixedPower L L R (frameRefl L) (ownSide L) (ownSide L)

theorem ordinaryPowerIsOrdinary {m n : Nat} (L : Block m) (R : Block n)
    (hl : Ordinary L) (hr : Ordinary R) : Ordinary (ordinaryPower L R) := by
  let e := strongPower_add_iso G5 m n
  constructor
  · change ((ordinary L R).P .N).image e.symm = _
    rw [ordinaryEven,hl.1,hl.2,hr.1,hr.2]
    have h := paritySplit G5 evenBase oddBase m n false
    change (paritySet evenBase oddBase (m+n) false).image e =
      evenProduct (paritySet evenBase oddBase m false) (paritySet evenBase oddBase m true)
        (paritySet evenBase oddBase n false) (paritySet evenBase oddBase n true) at h
    rw [← h]
    exact imageInverse e.toEquiv _
  · change ((ordinary L R).P .A).image e.symm ∪ ((ordinary L R).P .D).image e.symm = _
    rw [← Finset.image_union,ordinaryOdd,hl.1,hl.2,hr.1,hr.2]
    have h := paritySplit G5 evenBase oddBase m n true
    change (paritySet evenBase oddBase (m+n) true).image e =
      oddProduct (paritySet evenBase oddBase m false) (paritySet evenBase oddBase m true)
        (paritySet evenBase oddBase n false) (paritySet evenBase oddBase n true) at h
    rw [← h]
    exact imageInverse e.toEquiv _

#print axioms baseOrdinary
#print axioms ordinaryPowerIsOrdinary
end FalsifaiC7.Assembly
