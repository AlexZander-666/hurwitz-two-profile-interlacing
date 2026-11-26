import Hurwitz.Roots

/-! Polynomial rows in the original parameter, with denominators cleared before
specialization. The identification with the original recursion is separate. -/

namespace Hurwitz

noncomputable section

open Polynomial (X)

theorem one_add_ne_zero {b : ℝ} (hb : b ≠ -1) : 1 + b ≠ 0 := by
  intro h
  apply hb
  linarith

/-- The coefficient left after one factor of `1+b` is removed from the
cleared image of a quadratic in `b²/(1+b)`. -/
def dividedCoefficient (b c₀ c₁ c₂ : ℝ) : ℝ :=
  c₀ * (1 + b) ^ 2 + c₁ * (1 + b) * b ^ 2 + c₂ * b ^ 4

theorem dividedCoefficient_eq_reduced {b : ℝ} (hb : b ≠ -1) (c₀ c₁ c₂ : ℝ) :
    dividedCoefficient b c₀ c₁ c₂ =
      (1 + b) ^ 2 * (c₀ + c₁ * reducedParameter b + c₂ * reducedParameter b ^ 2) := by
  unfold dividedCoefficient reducedParameter
  field_simp [one_add_ne_zero hb]

def dividedP (b : ℝ) : Polynomial ℝ :=
  X * (X + 1) * (Polynomial.C (dividedCoefficient b 3402 16332 7650) * (X ^ 2 + 1) +
    Polynomial.C (dividedCoefficient b 12048 58266 27516) * X)

def dividedQ (b : ℝ) : Polynomial ℝ :=
  X * (Polynomial.C (dividedCoefficient b 16296 83724 41136) * (X ^ 4 + 1) +
    Polynomial.C (dividedCoefficient b 114256 592840 294504) * (X ^ 3 + X) +
    (Polynomial.C (dividedCoefficient b 172784 901200 450176) +
      2 * Polynomial.C (dividedCoefficient b 16296 83724 41136)) * X ^ 2)

/-- Candidate for the integer-normalized `(3,2)` recurrence row. -/
def integerP (b : ℝ) : Polynomial ℝ := Polynomial.C (1 + b) * dividedP b

/-- Candidate for the integer-normalized `(4,2)` recurrence row. -/
def integerQ (b : ℝ) : Polynomial ℝ := Polynomial.C (1 + b) * dividedQ b

theorem integerP_eq_reduced {b : ℝ} (hb : b ≠ -1) :
    integerP b = Polynomial.C ((1 + b) ^ 3) * reducedP (reducedParameter b) := by
  simp only [integerP, dividedP, dividedCoefficient_eq_reduced hb, reducedP, A, B, map_mul, map_pow]
  ring

theorem integerQ_eq_reduced {b : ℝ} (hb : b ≠ -1) :
    integerQ b = Polynomial.C ((1 + b) ^ 3) * reducedQ (reducedParameter b) := by
  simp only [integerQ, dividedQ, dividedCoefficient_eq_reduced hb, reducedQ, C, D, E,
    map_add, map_mul, map_pow, map_ofNat]
  ring

theorem integer_interlaces {b : ℝ} (hb : b ≠ -1) : InterlaceAtZero (integerP b) (integerQ b) := by
  rw [integerP_eq_reduced hb, integerQ_eq_reduced hb]
  have ha := pow_ne_zero 3 (one_add_ne_zero hb)
  exact (reduced_interlaces_parameter hb).scale ha ha

theorem normalized_interlaces {b : ℝ} (hb : b ≠ -1) :
    InterlaceAtZero (Polynomial.C (1 / 6 : ℝ) * integerP b)
      (Polynomial.C (1 / 8 : ℝ) * integerQ b) :=
  (integer_interlaces hb).scale (by norm_num) (by norm_num)

@[simp] theorem integerP_at_neg_one : integerP (-1) = 0 := by
  norm_num [integerP]

@[simp] theorem integerQ_at_neg_one : integerQ (-1) = 0 := by
  norm_num [integerQ]

theorem dividedP_at_neg_one_coeff_one : (dividedP (-1)).coeff 1 = 7650 := by
  change (dividedP (-1)).coeff (0 + 1) = 7650
  rw [dividedP, mul_assoc, Polynomial.coeff_X_mul]
  norm_num [dividedCoefficient, Polynomial.mul_coeff_zero]

theorem dividedQ_at_neg_one_coeff_one : (dividedQ (-1)).coeff 1 = 41136 := by
  change (dividedQ (-1)).coeff (0 + 1) = 41136
  rw [dividedQ, Polynomial.coeff_X_mul]
  norm_num [dividedCoefficient, Polynomial.mul_coeff_zero]

end
end Hurwitz
