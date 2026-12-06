/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT.
   Mathematical data derived from the public LVfa/BPZ/Inan certificate.
   Native finite evaluation is explicit; no registry-grade claim. -/
import FalsifaiC7.Factors
import FalsifaiC7.Parity
import FalsifaiC7.DigitArithmetic

namespace FalsifaiC7.FactorMasks
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.Parity
open ShannonBounds.BaseC7
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

/-- s* maps (a,b,c,d,e) to (a,2-c,e,b,2-d) modulo seven. -/
def sigma (x : BaseC7.Code) : BaseC7.Code :=
  ⟨(dgt 1 x + 7 * ((9 - dgt 49 x) % 7) + 49 * dgt 2401 x +
    343 * dgt 7 x + 2401 * ((9 - dgt 343 x) % 7)) % 16807, Nat.mod_lt _ (by decide)⟩

def unsigma (x : BaseC7.Code) : BaseC7.Code :=
  ⟨(dgt 1 x + 7 * dgt 343 x + 49 * ((9 - dgt 7 x) % 7) +
    343 * ((9 - dgt 2401 x) % 7) + 2401 * dgt 49 x) % 16807, Nat.mod_lt _ (by decide)⟩

theorem sigmaDigits : ∀ x : BaseC7.Code,
    dgt 1 (sigma x) = dgt 1 x ∧
    dgt 7 (sigma x) = (9 - dgt 49 x) % 7 ∧
    dgt 49 (sigma x) = dgt 2401 x ∧
    dgt 343 (sigma x) = dgt 7 x ∧
    dgt 2401 (sigma x) = (9 - dgt 343 x) % 7 := by
  intro x
  simpa only [sigma, dgt] using
    FalsifaiC7.DigitArithmetic.digitsOfPack
      (dgt 1 x) ((9-dgt 49 x)%7) (dgt 2401 x) (dgt 7 x) ((9-dgt 343 x)%7)
      (dgt_lt 1 x) (Nat.mod_lt _ (by decide)) (dgt_lt 2401 x)
      (dgt_lt 7 x) (Nat.mod_lt _ (by decide))

theorem sigma_inverse : ∀ x : BaseC7.Code, unsigma (sigma x) = x := by
  intro x
  apply Fin.ext
  change (dgt 1 (sigma x) + 7*dgt 343 (sigma x) +
    49*((9-dgt 7 (sigma x))%7) + 343*((9-dgt 2401 (sigma x))%7) +
    2401*dgt 49 (sigma x)) % 16807 = x.val
  rcases sigmaDigits x with ⟨h0,h1,h2,h3,h4⟩
  rw [h0,h1,h2,h3,h4,
    FalsifaiC7.DigitArithmetic.reflectionTwice _ (dgt_lt 49 x),
    FalsifaiC7.DigitArithmetic.reflectionTwice _ (dgt_lt 343 x)]
  exact FalsifaiC7.DigitArithmetic.codeReconstruction x

theorem sigma_injective : Function.Injective sigma := by
  intro x y h
  have hh := congrArg unsigma h
  simpa only [sigma_inverse] using hh

#print axioms sigmaDigits
#print axioms sigma_inverse

theorem reflectPreserves : ∀ a b : Fin 7,
    sconf ((9 - a.val) % 7) ((9 - b.val) % 7) = sconf a.val b.val := by decide

theorem reflectNat (a b : Nat) (ha : a < 7) (hb : b < 7) :
    sconf ((9 - a) % 7) ((9 - b) % 7) = sconf a b :=
  reflectPreserves ⟨a,ha⟩ ⟨b,hb⟩

theorem sigma_conf (x y : BaseC7.Code) : wconf (sigma x) (sigma y) = wconf x y := by
  have hx := sigmaDigits x
  have hy := sigmaDigits y
  unfold wconf
  rw [hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2,
      hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,hy.2.2.2.2]
  rw [reflectNat _ _ (dgt_lt 49 x) (dgt_lt 49 y),
      reflectNat _ _ (dgt_lt 343 x) (dgt_lt 343 y)]
  ac_rfl

def transformedFactorSet (i : Fin 21) : Finset BaseC7.Code :=
  (factorSet i).image sigma

theorem transformedSize (i : Fin 21) : (transformedFactorSet i).card = expectedSizes i := by
  rw [transformedFactorSet, Finset.card_image_of_injOn sigma_injective.injOn, allSizes]

theorem transformedIndependent (i : Fin 21) :
    G5.IsIndepSet ↑(transformedFactorSet i) := by
  intro x hx y hy hn ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  have huv : u ≠ v := fun h => hn (congrArg sigma h)
  exact factorIndependent i hu hv huv ⟨huv, by simpa only [sigma_conf] using ha.2⟩

theorem transformedSep (i j : Fin 21) (h : separation i j = true) :
    Sep G5 (transformedFactorSet i) (transformedFactorSet j) := by
  intro x hx y hy hc
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  apply crossSound i j h u hu v hv
  apply (conflict_G5 u v).mpr
  simpa only [sigma_conf] using (conflict_G5 (sigma u) (sigma v)).mp hc

def transformedRealisation : Realisation (Fin 21) separation G5 where
  P := transformedFactorSet
  hindep := transformedIndependent
  hsep := transformedSep

def evenBase : Finset BaseC7.Code := factorSet 1
def oddBase : Finset BaseC7.Code := factorSet 2 ∪ factorSet 3

/-- Empty, even-only, odd-only, both. Recomputed by Lean below. -/
def expected : Fin 21 → Counts :=
  ![⟨0, 320, 39, 0⟩,
    ⟨0, 206, 0, 116⟩,
    ⟨0, 4, 0, 15⟩,
    ⟨0, 0, 0, 26⟩,
    ⟨0, 2, 6, 0⟩,
    ⟨0, 2, 6, 0⟩,
    ⟨0, 2, 6, 0⟩,
    ⟨0, 206, 2, 114⟩,
    ⟨0, 205, 2, 116⟩,
    ⟨0, 206, 2, 115⟩,
    ⟨0, 206, 1, 115⟩,
    ⟨0, 206, 1, 115⟩,
    ⟨0, 206, 0, 117⟩,
    ⟨0, 4, 5, 10⟩,
    ⟨0, 2, 1, 23⟩,
    ⟨0, 2, 0, 24⟩,
    ⟨0, 1, 0, 25⟩,
    ⟨0, 4, 1, 14⟩,
    ⟨0, 4, 1, 14⟩,
    ⟨0, 1, 1, 24⟩,
    ⟨0, 4, 2, 13⟩]

theorem histMatches : ∀ (i : Fin 21) (m : Mask),
    profile (transformedFactorSet i) (graphMask G5 evenBase oddBase) m =
      (expected i).get m := by native_decide

/-- Executable histogram recurrence for the public side-code row. -/
def rowCounts : List (Fin 21) → Counts
  | [] => Counts.one
  | i :: is => (expected i).mul (rowCounts is)

def rowFar (row : List (Fin 21)) : Nat := (rowCounts row).avoid

#print axioms sigma_conf
#print axioms transformedRealisation
#print axioms histMatches
end FalsifaiC7.FactorMasks
