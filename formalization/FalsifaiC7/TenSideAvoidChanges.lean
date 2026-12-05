import FalsifaiC7.TenSideAvoidCore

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

theorem dropFarCard : (far G10 drops evenPair).card = 120 := by
  rw [farPair]
  native_decide

theorem addFarCard : (far G10 adds evenPair).card = 152 := by
  rw [farPair]
  native_decide


#print axioms dropFarCard
#print axioms addFarCard

end FalsifaiC7.TenSide
