import Hurwitz.DagCoefficientBridge
import Hurwitz.FullTable.Kernel32.Part000

/-! Closed exact enumeration for Proposition 4.18 at the two fixed inputs,
with no assumptions on the table or the cut-and-join recurrence. -/

namespace Hurwitz.Dag.FullTable

open Hurwitz.Connectivity Hurwitz.WordWeights Hurwitz.Reduction
open Polynomial (X)
open Recurrence (raw32 raw42 evalCoeffs)

private theorem root32_state : Kernel32.root.state = root32 := rfl

private theorem root32_count_bound : Kernel32.root.count < 2^64 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem root32_digits :
    Kernel32.root.packed = packDigits (2^64) (10^2) (digit 10 raw32) := by
  decide +kernel

theorem count32 : paperSum (1 : ℕ) 1 10 std5 mat5 9 = 1200336 := by
  have he := Kernel32.root_verified.1
  rw [root32_state] at he
  exact paper32_eq_count.trans he.symm

theorem coefficients32 {R : Type*} [CommRing R] (b t : R) :
    paperSum b t 10 std5 mat5 9 = evalCoeffs b t raw32 :=
  paper32_eq_polynomial_of_verified b t Kernel32.root_verified root32_state root32_count_bound root32_digits

theorem originalP_eq (b : ℝ) :
    originalP b = Polynomial.C (1/6 : ℝ) * integerP b :=
  originalP_of_verified b Kernel32.root_verified root32_state root32_count_bound root32_digits

theorem wordDigit32 (i : Fin (10^2)) :
    wordDigits (r := 9) std5 mat5 6 i.val = digit 10 raw32 i.val := by
  have hcount := Kernel32.root_verified.1
  have hpacked := Kernel32.root_verified.2
  rw [root32_state, ← paper32_eq_count, raw32_eq_exec] at hcount
  rw [root32_state, ← paper32_eq_packed, raw32_eq_exec] at hpacked
  exact wordDigits_of_packed std5 mat5 6 (by decide) (digit 10 raw32)
    (fun j hj ↦ digit32_lt ⟨j,hj⟩) (hcount ▸ root32_count_bound)
    (root32_digits.symm.trans hpacked) i.val i.isLt

#print axioms wordDigit32
#print axioms count32
#print axioms coefficients32

end Hurwitz.Dag.FullTable
