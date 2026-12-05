import FalsifaiC7.AssemblySideTwo

namespace FalsifaiC7.Assembly
open ShannonBounds SimpleGraph Letter FalsifaiC7.Gadget FalsifaiC7.Parity
open FalsifaiC7.PhysicalParity FalsifaiC7.FactorMasks FalsifaiC7.Factors
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8000

-- Style-only linter: avoid reduction of large physical Finsets.
set_option linter.constructorNameAsVariable false

def flatSide {k : Nat} (L : Block k) (S : Finset (Fin k → BaseC7.Code))
    (h : (strongPower G5 k).IsIndepSet ↑S) : Side L := ⟨S,h⟩

theorem flatSideJ {k : Nat} (L : Block k) (S : Finset (Fin k → BaseC7.Code))
    (h : (strongPower G5 k).IsIndepSet ↑S) : (flatSide L S h).j = S.card := rfl

theorem flatSideQ {k : Nat} (L : Block k) (S : Finset (Fin k → BaseC7.Code))
    (h : (strongPower G5 k).IsIndepSet ↑S) (ho : Ordinary L) :
    (flatSide L S h).q = (far (strongPower G5 k) S (paritySet evenBase oddBase k false)).card := by
  change (far (strongPower G5 k) S (L.P .N)).card = _
  rw [ho.1]


#print axioms flatSideJ
#print axioms flatSideQ

end FalsifaiC7.Assembly
