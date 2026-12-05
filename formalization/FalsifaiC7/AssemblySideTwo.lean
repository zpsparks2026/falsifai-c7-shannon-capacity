import FalsifaiC7.AssemblyGraphTransport
import FalsifaiC7.TenSide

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

def twoIso : strongProd G5 G5 ≃g strongPower G5 2 := twoIsoFor G5

theorem splitTwo (x : Fin 2 → BaseC7.Code) : twoIso.symm x = (x 0,x 1) :=
  splitTwoFor G5 x

theorem evenTwo : (paritySet evenBase oddBase 2 false).image twoIso.symm = TenSide.evenPair :=
  evenTwoFor G5 evenBase oddBase

def sideTwo : Finset (Fin 2 → BaseC7.Code) := TenSide.side.image twoIso

theorem sideTwoIndependent : (strongPower G5 2).IsIndepSet ↑sideTwo :=
  independentImageFor twoIso TenSide.side TenSide.sideIndependent

theorem sideTwoCard : sideTwo.card = 134753 :=
  (cardinalImageFor twoIso TenSide.side).trans TenSide.sideCard

theorem sideTwoFar : (far (strongPower G5 2) sideTwo (paritySet evenBase oddBase 2 false)).card = 27512 := by
  have h := farCardImageFor twoIso TenSide.side (paritySet evenBase oddBase 2 false)
  have h' := congrArg (fun N => (far (strongProd G5 G5) TenSide.side N).card) evenTwo
  exact h.trans (h'.trans TenSide.sideFarCard)

#print axioms evenTwo
#print axioms sideTwoIndependent
#print axioms sideTwoCard
#print axioms sideTwoFar

end FalsifaiC7.Assembly
