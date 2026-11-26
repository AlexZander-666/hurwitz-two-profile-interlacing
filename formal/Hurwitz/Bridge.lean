import Hurwitz.Rows
import Hurwitz.Recurrence

/-! Transfer the interlacing from the exact row identities to any realization
of the published connected cut-and-join recurrence. -/

namespace Hurwitz

noncomputable section

open Polynomial (X)
open Recurrence

theorem eval_raw32_eq_integerP (b : ℝ) :
    evalCoeffs (Polynomial.C b) X raw32 = integerP b := by
  apply Polynomial.funext
  intro t
  norm_num [raw32, integerP, dividedP, dividedCoefficient]
  ring

theorem eval_raw42_eq_integerQ (b : ℝ) :
    evalCoeffs (Polynomial.C b) X raw42 = integerQ b := by
  apply Polynomial.funext
  intro t
  norm_num [raw42, integerQ, dividedQ, dividedCoefficient]
  ring

theorem integer_rows_of_recurrence (b : ℝ) (F : State → Polynomial ℝ)
    (h : Satisfies416 (Polynomial.C b) X F) :
    F state32 = integerP b ∧ F state42 = integerQ b := by
  obtain ⟨h₃₂, h₄₂⟩ := rows_of_recurrence (Polynomial.C b) X F h
  exact ⟨h₃₂.trans (eval_raw32_eq_integerP b), h₄₂.trans (eval_raw42_eq_integerQ b)⟩

theorem rows_of_published416 (b : ℝ) (H : State → Polynomial ℝ)
    (h : SatisfiesPublished416 (Polynomial.C b) X H) :
    H state32 = Polynomial.C (1 / 6 : ℝ) * integerP b ∧
      H state42 = Polynomial.C (1 / 8 : ℝ) * integerQ b := by
  obtain ⟨h₃₂, h₄₂⟩ := rows_of_published_recurrence (Polynomial.C b) X H h
  rw [eval_raw32_eq_integerP] at h₃₂
  rw [eval_raw42_eq_integerQ] at h₄₂
  constructor
  · rw [← h₃₂, ← mul_assoc]
    have he : Polynomial.C (1 / 6 : ℝ) * (6 : Polynomial ℝ) = 1 := by
      rw [← map_ofNat Polynomial.C 6, ← map_mul]
      norm_num
    rw [he, one_mul]
  · rw [← h₄₂, ← mul_assoc]
    have he : Polynomial.C (1 / 8 : ℝ) * (8 : Polynomial ℝ) = 1 := by
      rw [← map_ofNat Polynomial.C 8, ← map_mul]
      norm_num
    rw [he, one_mul]

/-- All roots of the two rows satisfying the original Corollary 4.16, for
every real parameter other than `-1`. This includes `-2` and `0`. -/
theorem interlaces_of_published416 {b : ℝ} (hb : b ≠ -1) (H : State → Polynomial ℝ)
    (h : SatisfiesPublished416 (Polynomial.C b) X H) :
    InterlaceAtZero (H state32) (H state42) := by
  obtain ⟨h₃₂, h₄₂⟩ := rows_of_published416 b H h
  rw [h₃₂, h₄₂]
  exact normalized_interlaces hb

/-- The original rows specialize to zero at the excluded parameter. -/
theorem rows_at_neg_one_of_published416 (H : State → Polynomial ℝ)
    (h : SatisfiesPublished416 (Polynomial.C (-1)) X H) :
    H state32 = 0 ∧ H state42 = 0 := by
  obtain ⟨h₃₂, h₄₂⟩ := rows_of_published416 (-1) H h
  simp only [integerP_at_neg_one, integerQ_at_neg_one, mul_zero] at h₃₂ h₄₂
  exact ⟨h₃₂, h₄₂⟩

end
end Hurwitz
