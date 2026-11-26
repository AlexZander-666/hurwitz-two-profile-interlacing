import Hurwitz.DagDigits
import Hurwitz.DagRowProof
import Hurwitz.Bridge

/-! Connect a checked root's packed integer to an exact polynomial identity,
then specialize the original weighted matching sums to their strict root theorem. -/

namespace Hurwitz.Dag

open scoped BigOperators
open Hurwitz.Connectivity Hurwitz.WordWeights Hurwitz.Reduction
open Polynomial (X)
open Recurrence (raw32 raw42 evalCoeffs evalB)

def digit (stride : ℕ) (rows : Recurrence.Coeffs) (i : ℕ) : ℕ :=
  (((rows[i / stride]?.getD [])[i % stride]?).getD 0).toNat

theorem digit32_lt (i : Fin (10^2)) : digit 10 raw32 i.val < 2^64 := by
  apply (show ∀ j : Fin (10^2), digit 10 raw32 j.val < 2^64 from by decide +kernel)

theorem digit42_lt (i : Fin (11^2)) : digit 11 raw42 i.val < 2^64 := by
  apply (show ∀ j : Fin (11^2), digit 11 raw42 j.val < 2^64 from by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem digit32_eval {R : Type*} [CommRing R] (b t : R) :
    (∑ i ∈ Finset.range (10^2), (digit 10 raw32 i : R) * (b^(i%10) * t^(i/10))) =
      evalCoeffs b t raw32 := by
  norm_num [Finset.sum_range_succ, digit, raw32, Int.toNat]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem digit42_eval {R : Type*} [CommRing R] (b t : R) :
    (∑ i ∈ Finset.range (11^2), (digit 11 raw42 i : R) * (b^(i%11) * t^(i/11))) =
      evalCoeffs b t raw42 := by
  norm_num [Finset.sum_range_succ, digit, raw42, Int.toNat]
  ring

theorem paper32_eq_polynomial_of_verified {R : Type*} [CommRing R] (b t : R) {d : Datum}
    (verified : Verified 6 10 d) (hs : d.state = root32) (hc : d.count < 2^64)
    (hp : d.packed = packDigits (2^64) (10^2) (digit 10 raw32)) :
    paperSum b t 10 std5 mat5 9 = evalCoeffs b t raw32 := by
  have hcount := verified.1
  have hpacked := verified.2
  rw [hs, ← paper32_eq_count, raw32_eq_exec] at hcount
  rw [hs, ← paper32_eq_packed, raw32_eq_exec] at hpacked
  rw [raw32_eq_exec]
  exact (execSum_of_packed std5 mat5 6 b t (by decide) (digit 10 raw32)
    (fun i hi ↦ digit32_lt ⟨i,hi⟩) (hcount ▸ hc) (hp.symm.trans hpacked)).trans (digit32_eval b t)

theorem paper42_eq_polynomial_of_verified {R : Type*} [CommRing R] (b t : R) {d : Datum}
    (verified : Verified 8 11 d) (hs : d.state = root42) (hc : d.count < 2^64)
    (hp : d.packed = packDigits (2^64) (11^2) (digit 11 raw42)) :
    paperSum b t 12 std6 mat6 10 = evalCoeffs b t raw42 := by
  have hcount := verified.1
  have hpacked := verified.2
  rw [hs, ← paper42_eq_count, raw42_eq_exec] at hcount
  rw [hs, ← paper42_eq_packed, raw42_eq_exec] at hpacked
  rw [raw42_eq_exec]
  exact (execSum_of_packed std6 mat6 8 b t (by decide) (digit 11 raw42)
    (fun i hi ↦ digit42_lt ⟨i,hi⟩) (hcount ▸ hc) (hp.symm.trans hpacked)).trans (digit42_eval b t)

noncomputable def originalP (b : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / 6 : ℝ) * paperSum (Polynomial.C b) X 10 std5 mat5 9

noncomputable def originalQ (b : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / 8 : ℝ) * paperSum (Polynomial.C b) X 12 std6 mat6 10

theorem originalP_of_verified (b : ℝ) {d : Datum}
    (verified : Verified 6 10 d) (hs : d.state = root32) (hc : d.count < 2^64)
    (hp : d.packed = packDigits (2^64) (10^2) (digit 10 raw32)) :
    originalP b = Polynomial.C (1 / 6 : ℝ) * integerP b := by
  rw [originalP, paper32_eq_polynomial_of_verified _ _ verified hs hc hp, eval_raw32_eq_integerP]

theorem originalQ_of_verified (b : ℝ) {d : Datum}
    (verified : Verified 8 11 d) (hs : d.state = root42) (hc : d.count < 2^64)
    (hp : d.packed = packDigits (2^64) (11^2) (digit 11 raw42)) :
    originalQ b = Polynomial.C (1 / 8 : ℝ) * integerQ b := by
  rw [originalQ, paper42_eq_polynomial_of_verified _ _ verified hs hc hp, eval_raw42_eq_integerQ]

end Hurwitz.Dag
