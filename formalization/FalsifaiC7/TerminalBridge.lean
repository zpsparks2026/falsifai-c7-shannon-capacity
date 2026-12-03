/- Copyright (c) 2026 Zach Sparks (falsIF.ai). MIT.
   Uses the BPZ heterogeneous terminal-code theorem directly.
   The realisation, code and count hypotheses still need construction. -/
import FalsifaiC7.Endpoint
import ShannonBounds.Layered

namespace FalsifaiC7
open ShannonBounds SimpleGraph
open scoped BigOperators

def widths : Fin 10 → Nat := ![40,80,55,40,80,55,175,40,80,55]

theorem widths_sum : (∑ i, widths i) = 700 := by
  decide

/-- The exact BPZ interface for our ten aligned blocks.
    The actual mixed realisations and code remain open obligations. -/
theorem capacity_of_terminal
    {A : Type} [Fintype A] [DecidableEq A]
    (sep : A → A → Bool)
    (R : (i : Fin 10) → Realisation A sep
      (strongPower (cycleGraph 7) (widths i)))
    (K : ShannonBounds.Code A sep 10)
    (hcount : M ≤ ∑ x ∈ K.C, ∏ i, (R i).w (x i)) :
    (3.258840743626256307481363428131 : ℝ) <
      shannonCapacity (cycleGraph 7) := by
  apply capacity_of_indepNum
  have hb := le_indepNum_multiCode widths R K
  rw [widths_sum] at hb
  exact le_trans hcount hb

#print axioms capacity_of_terminal
end FalsifaiC7
