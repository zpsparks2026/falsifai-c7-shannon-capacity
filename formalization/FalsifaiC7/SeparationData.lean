/- Frozen C7 factor separation table, unchanged from Factors.lean.
   Data attribution retained in Factors.lean and upstream notices. -/
import Mathlib.Tactic

namespace FalsifaiC7.Factors

/-- The claimed separation table, derived by the public exact neighborhood replay.
    Lean checks every asserted positive table entry against the graph's conflict
    predicate, rather than trusting the generator. -/
def separation : Fin 21 → Fin 21 → Bool :=
  ![![false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
    ![false, false, true, true, true, true, true, false, false, false, false, false, false, true, true, true, true, true, true, true, true],
    ![false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, false, true, false],
    ![false, true, true, false, false, false, true, true, false, false, true, true, false, true, false, false, false, true, true, false, true],
    ![true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false],
    ![true, true, true, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false, false, false],
    ![true, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false],
    ![false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true],
    ![false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true],
    ![false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true],
    ![false, false, false, true, true, true, true, false, false, false, false, false, false, false, true, true, true, false, false, true, false],
    ![false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true],
    ![false, false, true, false, true, true, true, false, false, false, false, false, false, true, false, false, false, true, true, false, true],
    ![false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
    ![false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false, false],
    ![false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false, false],
    ![false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, true, false, true],
    ![false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, true, false],
    ![false, true, false, true, false, false, false, true, true, true, false, true, true, false, false, false, true, false, false, true, false],
    ![false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, true, false, false],
    ![false, true, false, true, false, false, false, true, true, true, false, true, true, false, false, false, true, false, false, false, false]]

end FalsifaiC7.Factors
