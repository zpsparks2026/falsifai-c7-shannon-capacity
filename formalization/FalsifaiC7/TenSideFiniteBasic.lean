import FalsifaiC7.TenSideData

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

-- Avoid normalization of huge concrete sets by a style-only linter.
set_option linter.constructorNameAsVariable false

theorem dropOK : dropsList.all inCore = true := by native_decide
theorem freshOK : addsList.all (fun p => !inCore p) = true := by native_decide
theorem dropCard : drops.card = 272 := by native_decide
theorem addCard : adds.card = 272 := by native_decide

def pointConf (p q : Point) : Bool := wconf p.1 q.1 && wconf p.2 q.2

theorem pointConf_iff (p q : Point) : pointConf p q = true ↔ conflict G10 p q := by
  rw [conflict_strongProd_iff,pointConf,Bool.and_eq_true,conflict_G5,conflict_G5]

theorem addedOK : addsList.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  native_decide


#print axioms dropOK
#print axioms freshOK
#print axioms dropCard
#print axioms addCard
#print axioms addedOK

end FalsifaiC7.TenSide
