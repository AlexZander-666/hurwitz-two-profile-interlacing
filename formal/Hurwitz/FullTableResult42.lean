import Hurwitz.DagCoefficientBridge
import Hurwitz.FullTable.Kernel42.Part008

/-! Closed exact enumeration for Proposition 4.18 at the two fixed inputs,
with no assumptions on the table or the cut-and-join recurrence. -/

namespace Hurwitz.Dag.FullTable

open Hurwitz.Connectivity Hurwitz.WordWeights Hurwitz.Reduction
open Polynomial (X)
open Recurrence (raw32 raw42 evalCoeffs)

private theorem root42_state : Kernel42.root.state = root42 := rfl

private theorem root42_count_bound : Kernel42.root.count < 2^64 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem root42_digits :
    Kernel42.root.packed = packDigits (2^64) (11^2) (digit 11 raw42) := by
  decide +kernel

theorem count42 : paperSum (1 : ℕ) 1 12 std6 mat6 10 = 15826400 := by
  have he := Kernel42.root_verified.1
  rw [root42_state] at he
  exact paper42_eq_count.trans he.symm

theorem coefficients42 {R : Type*} [CommRing R] (b t : R) :
    paperSum b t 12 std6 mat6 10 = evalCoeffs b t raw42 :=
  paper42_eq_polynomial_of_verified b t Kernel42.root_verified root42_state root42_count_bound root42_digits

theorem originalQ_eq (b : ℝ) :
    originalQ b = Polynomial.C (1/8 : ℝ) * integerQ b :=
  originalQ_of_verified b Kernel42.root_verified root42_state root42_count_bound root42_digits

theorem wordDigit42 (i : Fin (11^2)) :
    wordDigits (r := 10) std6 mat6 8 i.val = digit 11 raw42 i.val := by
  have hcount := Kernel42.root_verified.1
  have hpacked := Kernel42.root_verified.2
  rw [root42_state, ← paper42_eq_count, raw42_eq_exec] at hcount
  rw [root42_state, ← paper42_eq_packed, raw42_eq_exec] at hpacked
  exact wordDigits_of_packed std6 mat6 8 (by decide) (digit 11 raw42)
    (fun j hj ↦ digit42_lt ⟨j,hj⟩) (hcount ▸ root42_count_bound)
    (root42_digits.symm.trans hpacked) i.val i.isLt

#print axioms wordDigit42
#print axioms count42
#print axioms coefficients42

end Hurwitz.Dag.FullTable
