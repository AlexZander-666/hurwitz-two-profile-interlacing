import Hurwitz.Signs

/-! The two real quadratics that determine the interlacing. -/

namespace Hurwitz

noncomputable section

def middleW (x : ℝ) : ℝ := -B x / A x

theorem middleW_lt_neg_two {x : ℝ} (h : Signs x) : middleW x < -2 := by
  unfold middleW
  apply (div_lt_iff₀ h.A_pos).2
  linarith [h.B_sub_two_A_pos]

theorem center_scale {x : ℝ} (h : Signs x) : A x * middleW x = -B x := by
  unfold middleW
  field_simp [h.A_pos.ne']

theorem quadratic_middleW_neg {x : ℝ} (h : Signs x) : quadratic x (middleW x) < 0 := by
  have he : A x ^ 2 * quadratic x (middleW x) = -K x := by
    unfold quadratic middleW K
    field_simp [h.A_pos.ne']
    ring
  have hn : A x ^ 2 * quadratic x (middleW x) < 0 := by
    rw [he]
    exact neg_neg_of_pos h.K_pos
  apply lt_of_mul_lt_mul_left (a := A x ^ 2) _ (sq_nonneg _)
  simpa only [mul_zero] using hn

/-- The two outer roots bracket the linear root and lie strictly to the left of `-2`. -/
theorem quadratic_root_data {x : ℝ} (h : Signs x) :
    ∃ w₁ w₂ : ℝ, w₁ < middleW x ∧ middleW x < w₂ ∧ w₂ < -2 ∧
      C x * (w₁ + w₂) = -D x ∧ C x * (w₁ * w₂) = E x := by
  have hc : 0 < C x := h.C_pos
  have hden : 0 < 2 * C x := by positivity
  let disc := D x ^ 2 - 4 * C x * E x
  have hneg := mul_neg_of_pos_of_neg (show 0 < 4 * C x by positivity) (quadratic_middleW_neg h)
  have hsq : (2 * C x * middleW x + D x) ^ 2 < disc := by
    dsimp [disc]
    unfold quadratic at hneg
    nlinarith only [hneg]
  have hdisc : 0 < disc := (sq_nonneg _).trans_lt hsq
  let rad := Real.sqrt disc
  have hrad : rad ^ 2 = disc := Real.sq_sqrt hdisc.le
  rw [← hrad] at hsq
  have hb := abs_lt_of_sq_lt_sq' hsq (Real.sqrt_nonneg disc)
  let w₁ := (-D x - rad) / (2 * C x)
  let w₂ := (-D x + rad) / (2 * C x)
  have hleft : w₁ < middleW x := by
    dsimp [w₁]
    apply (div_lt_iff₀ hden).2
    linarith only [hb.1]
  have hright : middleW x < w₂ := by
    dsimp [w₂]
    apply (lt_div_iff₀ hden).2
    linarith only [hb.2]
  have hsum : C x * (w₁ + w₂) = -D x := by
    dsimp [w₁, w₂]
    field_simp [hc.ne']
    ring
  have hprod : C x * (w₁ * w₂) = E x := by
    dsimp [w₁, w₂]
    field_simp [hc.ne']
    dsimp [disc] at hrad
    nlinarith only [hrad]
  have hfactor (w : ℝ) : quadratic x w = C x * (w - w₁) * (w - w₂) := by
    calc
      quadratic x w = C x * w ^ 2 - (C x * (w₁ + w₂)) * w + C x * (w₁ * w₂) := by
        rw [hsum, hprod]
        unfold quadratic
        ring
      _ = _ := by ring
  have hminus := h.quadratic_neg_two_pos
  rw [hfactor] at hminus
  have hmid := middleW_lt_neg_two h
  have hleading : 0 < C x * (-2 - w₁) := mul_pos hc (by linarith only [hleft, hmid])
  have hend := (mul_pos_iff_of_pos_left hleading).mp hminus
  exact ⟨w₁, w₂, hleft, hright, by linarith only [hend], hsum, hprod⟩

def rMinus (w : ℝ) : ℝ := (w - Real.sqrt (w ^ 2 - 4)) / 2

def rPlus (w : ℝ) : ℝ := (w + Real.sqrt (w ^ 2 - 4)) / 2

theorem rMinus_lt_neg_one {w : ℝ} (hw : w < -2) : rMinus w < -1 := by
  unfold rMinus
  linarith only [hw, Real.sqrt_nonneg (w ^ 2 - 4)]

theorem rMinus_add_rPlus (w : ℝ) : rMinus w + rPlus w = w := by
  unfold rMinus rPlus
  ring

theorem rMinus_mul_rPlus {w : ℝ} (hw : w < -2) : rMinus w * rPlus w = 1 := by
  have hd : 0 ≤ w ^ 2 - 4 := by
    have hp := mul_nonneg (show 0 ≤ -w - 2 by linarith) (show 0 ≤ -w + 2 by linarith)
    nlinarith only [hp]
  have hsq := Real.sq_sqrt hd
  unfold rMinus rPlus
  nlinarith only [hsq]

theorem rPlus_eq_inv {w : ℝ} (hw : w < -2) : rPlus w = (rMinus w)⁻¹ := by
  have hnegative : rMinus w < 0 := (rMinus_lt_neg_one hw).trans (by norm_num)
  rw [← one_div, eq_div_iff hnegative.ne, mul_comm, rMinus_mul_rPlus hw]

theorem rPlus_bounds {w : ℝ} (hw : w < -2) : -1 < rPlus w ∧ rPlus w < 0 := by
  have hm := rMinus_lt_neg_one hw
  have hn : rMinus w < 0 := hm.trans (by norm_num)
  rw [rPlus_eq_inv hw]
  refine ⟨?_, inv_lt_zero'.2 hn⟩
  simpa using (inv_lt_inv_of_neg (by norm_num : (-1 : ℝ) < 0) hn).2 hm

theorem rMinus_lt_rMinus {u v : ℝ} (huv : u < v) (hv : v < -2) : rMinus u < rMinus v := by
  have hmul := mul_nonneg (show 0 ≤ v - u by linarith) (show 0 ≤ -u - v by linarith)
  have hs := Real.sqrt_le_sqrt (show v ^ 2 - 4 ≤ u ^ 2 - 4 by nlinarith only [hmul])
  unfold rMinus
  linarith only [huv, hs]

theorem rPlus_lt_rPlus {u v : ℝ} (huv : u < v) (hv : v < -2) : rPlus v < rPlus u := by
  have hu := huv.trans hv
  have hn (w : ℝ) (hw : w < -2) : rMinus w < 0 :=
    (rMinus_lt_neg_one hw).trans (by norm_num)
  rw [rPlus_eq_inv hv, rPlus_eq_inv hu]
  exact (inv_lt_inv_of_neg (hn v hv) (hn u hu)).2 (rMinus_lt_rMinus huv hv)

end
end Hurwitz
