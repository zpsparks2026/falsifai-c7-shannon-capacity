/- Copyright (c) 2026 Zach Sparks (falsIF.ai).
   Mathematical-only MIT license, see licenses/Sparks-MIT.txt.
   Extends the arithmetic/capacity bridge in Buys, Polak, Zuiddam,
   ShannonBounds.Decimal and Defs, pinned at aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65.
   Work in progress: compilation and axiom audit pending. -/
import ShannonBounds.Decimal
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace FalsifaiC7

open SimpleGraph ShannonBounds
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 30000

def M : Nat := 139378634277204277535049370701991748901116919913215448049392524210263748133336777762798337603789785471416863666113792883695494527869663795488114774065833470610571681687297779984076173855333132924808218813401171987852273877509461747948237758270688213117533297991579716601634473827674148235416661201531952677962373180634886269469455473645030682122639219240887361
def upstreamM : Nat := 139378525928406168004784395332304259694438466392961256063273883576658394231055098315297790435505471832192329614085277745467826589081816247669845670125913734503590240006707516721749614285423336433246532074595820776330470751344530644688480938630141062323446353003200241929602920312300523032955833438800970207390919420695449540530748023764927638346662270944410689
def q : Nat := 3258840743626256307481363428131
def qPlus : Nat := 32588407436262563074813634281311

/-- Arithmetic only: does not certify an independent set. -/
theorem cardinalityImproves : upstreamM < M := by decide

/-- Exact 30-place enclosure of the 700th root of M. -/
theorem rootBracket :
    q ^ 700 < M * (10 ^ 30) ^ 700 ∧
      M * (10 ^ 30) ^ 700 < (q + 1) ^ 700 := by
  constructor <;> decide

/-- A strictly larger rational, sufficient to prove the published strict inequality. -/
theorem innerBracket : qPlus ^ 700 ≤ M * (10 ^ 31) ^ 700 := by decide

/-- The remaining combinatorial obligation is explicit, not an axiom. -/
theorem capacity_of_indepNum
    (h : M ≤ (strongPower (cycleGraph 7) 700).indepNum) :
    (3.258840743626256307481363428131 : ℝ) <
      shannonCapacity (cycleGraph 7) := by
  have hroot : ((M : Nat) : ℝ) ^ ((1 : ℝ) / (700 : Nat)) ≤
      shannonCapacity (cycleGraph 7) := by
    calc
      _ ≤ (((strongPower (cycleGraph 7) 700).indepNum : Nat) : ℝ) ^
          ((1 : ℝ) / (700 : Nat)) := by
            apply Real.rpow_le_rpow (by positivity) _ (by positivity)
            exact_mod_cast h
      _ ≤ _ := shannonCapacity_ge_root (cycleGraph 7) 700 (by norm_num)
  have hr : ((qPlus : Nat) : ℝ) / ((10 ^ 31 : Nat) : ℝ) ≤
      shannonCapacity (cycleGraph 7) :=
    Decimal.decimal_le (by norm_num) (by norm_num) innerBracket hroot
  exact lt_of_lt_of_le (by norm_num [qPlus]) hr

#print axioms cardinalityImproves
#print axioms rootBracket
#print axioms innerBracket
#print axioms capacity_of_indepNum

end FalsifaiC7
