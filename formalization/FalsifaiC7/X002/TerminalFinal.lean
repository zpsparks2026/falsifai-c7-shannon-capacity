/- X002 exact terminal integration candidate.
   The old checked abstract Code is retained unchanged; its old weights are not
   used. The new numeric proof must bind to exactly the same ordered raw words.
   No final theorem is claimed by this source until Lean compilation and audit. -/
import FalsifaiC7.GeneratedTerminal.ArithmeticTransport
import FalsifaiC7.X002.TerminalNumericTotal
import FalsifaiC7.X002.Endpoint

namespace FalsifaiC7.X002
open ShannonBounds SimpleGraph
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000
set_option exponentiation.threshold 50000

/-- Kernel checks the actual ordered list identity, not a digest or external assertion. -/
theorem terminalRawMatch :
    FalsifaiC7.GeneratedTerminal.raw.toList = TerminalNumeric.rawAll := by
  rfl

/-- Reweight the exact previously checked abstract terminal code. -/
theorem terminalWeightExact :
    (∑ x ∈ FalsifaiC7.GeneratedTerminal.code.C,
      ∏ i, TerminalNumeric.alignedWeight i (x i)) = M := by
  rw [FalsifaiC7.GeneratedTerminal.terminalSumRaw
    (fun x => ∏ i, TerminalNumeric.alignedWeight i (x i))]
  change (FalsifaiC7.GeneratedTerminal.raw.toList.map TerminalNumeric.weightAt).sum = M
  rw [terminalRawMatch, TerminalNumeric.weightTotal] <;> rfl

/-- The only remaining hypothesis is the new actual physical realization with
    exactly the new token weights, not a claim about the old physical sets. -/
theorem capacityFromPhysical
    (R : (i : Fin 10) → Realisation (Fin 87) FalsifaiC7.GeneratedTerminal.sep
      (strongPower (cycleGraph 7) (FalsifaiC7.widths i)))
    (hweights : ∀ i a, (R i).w a = TerminalNumeric.alignedWeight i a) :
    (3.258840746644975107662540776574 : ℝ) < shannonCapacity (cycleGraph 7) := by
  apply capacity_of_indepNum
  have hb := le_indepNum_multiCode FalsifaiC7.widths R FalsifaiC7.GeneratedTerminal.code
  rw [FalsifaiC7.widths_sum] at hb
  have hc : M = ∑ x ∈ FalsifaiC7.GeneratedTerminal.code.C, ∏ i, (R i).w (x i) := by
    simp only [hweights, terminalWeightExact]
  exact le_trans hc.le hb

#print axioms terminalRawMatch
#print axioms terminalWeightExact
#print axioms capacityFromPhysical
end FalsifaiC7.X002
