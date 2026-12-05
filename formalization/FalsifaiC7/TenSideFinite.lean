import FalsifaiC7.TenSideFiniteBasic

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

/-- Only points in the closed confusability fibre of an insertion need
    inspection. Every such original point must occur in the removal list. -/
def fibreOK (p : Point) (i : Fin 7) : Bool :=
  ((tList (rectLabels i).1).filter (wconf p.1)).all (fun x =>
    ((tList (rectLabels i).2).filter (wconf p.2)).all (fun y => dropsList.contains (x,y)))

theorem allFibresOK : addsList.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  native_decide


#print axioms allFibresOK

end FalsifaiC7.TenSide
