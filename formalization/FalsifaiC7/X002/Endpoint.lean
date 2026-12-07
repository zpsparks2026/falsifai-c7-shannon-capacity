/- Copyright (c) 2026 Zach Sparks (falsIF.ai).
   Mathematical-only MIT license, see licenses/Sparks-MIT.txt.
   Extends the arithmetic/capacity bridge in Buys, Polak, Zuiddam,
   ShannonBounds.Decimal and Defs, pinned at aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65.
   Work in progress: compilation and axiom audit pending. -/
import ShannonBounds.Decimal
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace FalsifaiC7.X002

open SimpleGraph ShannonBounds
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 30000

def M : Nat := 139378724653369014033750657123420899399523525521271553197842663295899442319343601848368244063934921692332730272737566308452268689847974020923185447361642258275915341792922859564362645147500435020288550178353436904042913734564101472212905597121886517701200819132959165633937585482054983194240086570664957722993313031167181107929981098140215852936231859734761537
def upstreamM : Nat := 139378678161971059967675261832239817126670529101908245059609827825387180764420383823055704139298072243481842610504634345211140125629595331950800569860620421996017739755334218768127868414410541230027650001257732904130663432842096168903815137604072855485570818126666152335625793756831656220570823898539667158445940317896968925225688928299189061359434702168851521
def q : Nat := 3258840746644975107662540776574
def qPlus : Nat := 32588407466449751076625407765741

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
    (3.258840746644975107662540776574 : ℝ) <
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

end FalsifaiC7.X002
