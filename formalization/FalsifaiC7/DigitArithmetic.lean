/- Copyright (c) 2026 Zach Sparks (falsIF.ai). MIT.
   Symbolic radix-seven transport for the existing C7 coordinate permutations.
   Candidate source: compiler acceptance pending. -/
import ShannonBounds.BaseC7Data
import Mathlib.Tactic

namespace FalsifaiC7.DigitArithmetic
open ShannonBounds.BaseC7
set_option maxHeartbeats 4000000

/-- The five digits of a packed word are the supplied digits, without a
    full enumeration of the 16807 possible words. -/
theorem digitsOfPack (a b c d e : Nat)
    (ha : a < 7) (hb : b < 7) (hc : c < 7) (hd : d < 7) (he : e < 7) :
    let z := (a + 7*b + 49*c + 343*d + 2401*e) % 16807
    z / 1 % 7 = a ∧ z / 7 % 7 = b ∧ z / 49 % 7 = c ∧
      z / 343 % 7 = d ∧ z / 2401 % 7 = e := by
  dsimp
  have hz : a + 7*b + 49*c + 343*d + 2401*e < 16807 := by omega
  rw [Nat.mod_eq_of_lt hz]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Repack exactly the five digits of the original encoded word. -/
theorem codeReconstruction (x : Code) :
    (dgt 1 x + 7*dgt 7 x + 49*dgt 49 x + 343*dgt 343 x +
      2401*dgt 2401 x) % 16807 = x.val := by
  have hx : x.val < 16807 := x.isLt
  have h0 : dgt 1 x + 7*(x.val/7) = x.val := by
    simpa [dgt] using Nat.mod_add_div x.val 7
  have h1 : dgt 7 x + 7*(x.val/49) = x.val/7 := by
    simpa only [dgt, Nat.div_div_eq_div_mul, show 7*7 = 49 by decide] using
      Nat.mod_add_div (x.val/7) 7
  have h2 : dgt 49 x + 7*(x.val/343) = x.val/49 := by
    simpa only [dgt, Nat.div_div_eq_div_mul, show 49*7 = 343 by decide] using
      Nat.mod_add_div (x.val/49) 7
  have h3 : dgt 343 x + 7*(x.val/2401) = x.val/343 := by
    simpa only [dgt, Nat.div_div_eq_div_mul, show 343*7 = 2401 by decide] using
      Nat.mod_add_div (x.val/343) 7
  have h4 : dgt 2401 x = x.val/2401 := by
    change (x.val/2401) % 7 = x.val/2401
    exact Nat.mod_eq_of_lt (by omega)
  have h : dgt 1 x + 7*dgt 7 x + 49*dgt 49 x + 343*dgt 343 x +
      2401*dgt 2401 x = x.val := by omega
  rw [h, Nat.mod_eq_of_lt hx]

theorem reflectionTwice (a : Nat) (ha : a < 7) :
    (9 - (9 - a) % 7) % 7 = a := by omega

#print axioms digitsOfPack
#print axioms codeReconstruction
#print axioms reflectionTwice
end FalsifaiC7.DigitArithmetic
