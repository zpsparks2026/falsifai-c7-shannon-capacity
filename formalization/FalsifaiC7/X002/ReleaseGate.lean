/- X002 release-gate candidate. This file is not evidence of compilation.
   Its exact statement must be accepted by the Lean kernel after every
   physical and numerical proof has compiled. -/
import FalsifaiC7.X002.GeneratedDAG.Final

namespace FalsifaiC7.X002
open ShannonBounds SimpleGraph

theorem certifiedLowerBound :
    (3.258840746644975107662540776574 : ℝ) <
      shannonCapacity (cycleGraph 7) :=
  FalsifaiC7.X002.GeneratedDAG.c7LowerBound

#print axioms FalsifaiC7.X002.GeneratedDAG.c7LowerBound
#print axioms certifiedLowerBound
end FalsifaiC7.X002
