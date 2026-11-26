import Mathlib

/-! The five exact sign tests for the reduced parameter of the two given rows. -/

namespace Hurwitz

noncomputable section

def A (x : ℝ) : ℝ := 3402 + 16332 * x + 7650 * x ^ 2
def B (x : ℝ) : ℝ := 12048 + 58266 * x + 27516 * x ^ 2
def C (x : ℝ) : ℝ := 16296 + 83724 * x + 41136 * x ^ 2
def D (x : ℝ) : ℝ := 114256 + 592840 * x + 294504 * x ^ 2
def E (x : ℝ) : ℝ := 172784 + 901200 * x + 450176 * x ^ 2

def quadratic (x w : ℝ) : ℝ := C x * w ^ 2 + D x * w + E x

def K (x : ℝ) : ℝ := A x * D x * B x - C x * B x ^ 2 - E x * A x ^ 2

structure Signs (x : ℝ) : Prop where
  A_pos : 0 < A x
  C_pos : 0 < C x
  B_sub_two_A_pos : 0 < B x - 2 * A x
  quadratic_neg_two_pos : 0 < quadratic x (-2)
  K_pos : 0 < K x

theorem signs_of_nonnegative (x : ℝ) (hx : 0 ≤ x) : Signs x := by
  constructor
  · unfold A
    positivity
  · unfold C
    positivity
  · have he : B x - 2 * A x = 5244 + 25602 * x + 12216 * x ^ 2 := by
      unfold A B
      ring
    rw [he]
    positivity
  · have he : quadratic x (-2) = 9456 + 50416 * x + 25712 * x ^ 2 := by
      unfold quadratic C D E
      ring
    rw [he]
    positivity
  · have he : K x = 317876360256 + 4766243871744 * x + 26107131518208 * x ^ 2 +
          62637881926320 * x ^ 3 + 63140083225056 * x ^ 4 +
          27886920946272 * x ^ 5 + 4501591118784 * x ^ 6 := by
      unfold K A B C D E
      ring
    rw [he]
    positivity

theorem signs_of_shifted_nonnegative (s : ℝ) (hs : 0 ≤ s) : Signs (-4 - s) := by
  constructor
  · have he : A (-4 - s) = 60474 + 44868 * s + 7650 * s ^ 2 := by
      unfold A
      ring
    rw [he]
    positivity
  · have he : C (-4 - s) = 339576 + 245364 * s + 41136 * s ^ 2 := by
      unfold C
      ring
    rw [he]
    positivity
  · have he : B (-4 - s) - 2 * A (-4 - s) = 98292 + 72126 * s + 12216 * s ^ 2 := by
      unfold A B
      ring
    rw [he]
    positivity
  · have he : quadratic (-4 - s) (-2) = 219184 + 155280 * s + 25712 * s ^ 2 := by
      unfold quadratic C D E
      ring
    rw [he]
    positivity
  · have he : K (-4 - s) = 2436314041051200 + 5323850804005632 * s +
          4774381028524224 * s ^ 2 + 2247732730314576 * s ^ 3 +
          585783532807776 * s ^ 4 + 80151265904544 * s ^ 5 + 4501591118784 * s ^ 6 := by
      unfold K A B C D E
      ring
    rw [he]
    positivity

theorem signs_of_le_neg_four (x : ℝ) (hx : x ≤ -4) : Signs x := by
  have h : 0 ≤ -4 - x := sub_nonneg.mpr hx
  simpa only [sub_sub_cancel] using signs_of_shifted_nonnegative (-4 - x) h

def reducedParameter (b : ℝ) : ℝ := b ^ 2 / (1 + b)

theorem parameter_halfaxes {b : ℝ} (hb : b ≠ -1) :
    0 ≤ reducedParameter b ∨ reducedParameter b ≤ -4 := by
  have hne : 1 + b ≠ 0 := by
    intro he
    apply hb
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · right
    have he : reducedParameter b + 4 = (b + 2) ^ 2 / (1 + b) := by
      unfold reducedParameter
      field_simp
      ring
    have hh : (b + 2) ^ 2 / (1 + b) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
    linarith
  · exact Or.inl (div_nonneg (sq_nonneg _) hpos.le)

/-- The five tests are strict on the full real parameter domain of the reduced rows. -/
theorem signs_parameter {b : ℝ} (hb : b ≠ -1) : Signs (reducedParameter b) :=
  (parameter_halfaxes hb).elim (signs_of_nonnegative _) (signs_of_le_neg_four _)

@[simp] theorem parameter_at_neg_two : reducedParameter (-2) = -4 := by
  norm_num [reducedParameter]

@[simp] theorem parameter_at_zero : reducedParameter 0 = 0 := by
  norm_num [reducedParameter]

theorem signs_at_neg_two : Signs (reducedParameter (-2)) :=
  signs_parameter (by norm_num)

theorem signs_at_zero : Signs (reducedParameter 0) :=
  signs_parameter (by norm_num)

end
end Hurwitz
