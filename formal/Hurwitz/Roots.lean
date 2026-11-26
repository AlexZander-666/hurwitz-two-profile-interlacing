import Hurwitz.Quadratics

/-! Exact degrees, root multisets and strict root order of the reduced polynomial rows. -/

namespace Hurwitz

noncomputable section

open Polynomial (X)

/-- The short row after removing the parameter-dependent scalar. -/
def reducedP (x : ℝ) : Polynomial ℝ :=
  X * (X + 1) * (Polynomial.C (A x) * (X ^ 2 + 1) + Polynomial.C (B x) * X)

/-- The long row after removing the parameter-dependent scalar. -/
def reducedQ (x : ℝ) : Polynomial ℝ :=
  X * (Polynomial.C (C x) * (X ^ 4 + 1) + Polynomial.C (D x) * (X ^ 3 + X) +
    Polynomial.C (E x + 2 * C x) * X ^ 2)

def reciprocalQuadratic (w : ℝ) : Polynomial ℝ :=
  X ^ 2 - Polynomial.C w * X + 1

theorem reciprocalQuadratic_factor {w : ℝ} (hw : w < -2) :
    reciprocalQuadratic w = (X - Polynomial.C (rMinus w)) * (X - Polynomial.C (rPlus w)) := by
  have hs : Polynomial.C (rMinus w) + Polynomial.C (rPlus w) = Polynomial.C w := by
    rw [← map_add, rMinus_add_rPlus]
  have hp : Polynomial.C (rMinus w) * Polynomial.C (rPlus w) = 1 := by
    rw [← map_mul, rMinus_mul_rPlus hw, map_one]
  calc
    reciprocalQuadratic w = X ^ 2 - (Polynomial.C (rMinus w) + Polynomial.C (rPlus w)) * X +
        Polynomial.C (rMinus w) * Polynomial.C (rPlus w) := by
      rw [hs, hp]
      rfl
    _ = _ := by ring

private theorem reducedP_factor {x : ℝ} (h : Signs x) :
    reducedP x = Polynomial.C (A x) * X * (X + 1) * reciprocalQuadratic (middleW x) := by
  have hscale : Polynomial.C (A x) * Polynomial.C (middleW x) = -Polynomial.C (B x) := by
    rw [← map_mul, center_scale h, map_neg]
  calc
    reducedP x = X * (X + 1) * (Polynomial.C (A x) * (X ^ 2 + 1) -
        (Polynomial.C (A x) * Polynomial.C (middleW x)) * X) := by
      rw [hscale]
      unfold reducedP
      ring
    _ = _ := by unfold reciprocalQuadratic; ring

private theorem reducedQ_factor {x w₁ w₂ : ℝ}
    (hsum : C x * (w₁ + w₂) = -D x) (hprod : C x * (w₁ * w₂) = E x) :
    reducedQ x = Polynomial.C (C x) * X * reciprocalQuadratic w₁ * reciprocalQuadratic w₂ := by
  have hsumC : Polynomial.C (C x) * (Polynomial.C w₁ + Polynomial.C w₂) = -Polynomial.C (D x) := by
    rw [← map_add, ← map_mul, hsum, map_neg]
  have hprodC : Polynomial.C (C x) * (Polynomial.C w₁ * Polynomial.C w₂) = Polynomial.C (E x) := by
    rw [← map_mul, ← map_mul, hprod]
  calc
    reducedQ x = X * (Polynomial.C (C x) * (X ^ 4 + 1) -
        (Polynomial.C (C x) * (Polynomial.C w₁ + Polynomial.C w₂)) * (X ^ 3 + X) +
        (Polynomial.C (C x) * (Polynomial.C w₁ * Polynomial.C w₂) +
          2 * Polynomial.C (C x)) * X ^ 2) := by
      rw [hsumC, hprodC]
      unfold reducedQ
      simp only [map_add, map_mul, map_ofNat]
      ring
    _ = _ := by unfold reciprocalQuadratic; ring

/-- The entire multiset of roots is given with multiplicity. The second root
of the short row is `-1`; the greatest root of both rows is a simple `0`. -/
def InterlaceAtZero (p q : Polynomial ℝ) : Prop :=
  p.natDegree = 4 ∧ q.natDegree = 5 ∧
    ∃ q₁ p₁ q₂ q₃ p₃ q₄ : ℝ,
      q₁ < p₁ ∧ p₁ < q₂ ∧ q₂ < -1 ∧ -1 < q₃ ∧ q₃ < p₃ ∧ p₃ < q₄ ∧ q₄ < 0 ∧
        p.roots = ([p₁, -1, p₃, 0] : List ℝ) ∧ q.roots = ([q₁, q₂, q₃, q₄, 0] : List ℝ)

theorem InterlaceAtZero.scale {p q : Polynomial ℝ} (h : InterlaceAtZero p q)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    InterlaceAtZero (Polynomial.C a * p) (Polynomial.C b * q) := by
  simpa only [InterlaceAtZero, Polynomial.natDegree_C_mul ha, Polynomial.natDegree_C_mul hb,
    Polynomial.roots_C_mul _ ha, Polynomial.roots_C_mul _ hb] using h

theorem InterlaceAtZero.roots_nodup {p q : Polynomial ℝ} (h : InterlaceAtZero p q) :
    p.roots.Nodup ∧ q.roots.Nodup := by
  obtain ⟨_, _, q₁, p₁, q₂, q₃, p₃, q₄, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hp, hq⟩ := h
  rw [hp, hq, Multiset.coe_nodup, Multiset.coe_nodup]
  constructor <;>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or] <;>
    (repeat' apply And.intro)
  all_goals first | exact not_false | exact ne_of_lt (by linarith)

theorem InterlaceAtZero.common_root_iff {p q : Polynomial ℝ} (h : InterlaceAtZero p q) (r : ℝ) :
    p.IsRoot r ∧ q.IsRoot r ↔ r = 0 := by
  obtain ⟨hdp, hdq, q₁, p₁, q₂, q₃, p₃, q₄, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hp, hq⟩ := h
  have hp₀ : p ≠ 0 := by
    intro he
    simp [he] at hdp
  have hq₀ : q ≠ 0 := by
    intro he
    simp [he] at hdq
  rw [← Polynomial.mem_roots hp₀, ← Polynomial.mem_roots hq₀, hp, hq]
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h | h | h | h, k | k | k | k | k⟩ <;> linarith
  · intro hr
    simp [hr]

private theorem degree_ofMultiset (s : Multiset ℝ) :
    (Polynomial.ofMultiset s).natDegree = s.card :=
  Polynomial.natDegree_multiset_prod_X_sub_C_eq_card s

theorem reduced_interlaces {x : ℝ} (h : Signs x) : InterlaceAtZero (reducedP x) (reducedQ x) := by
  obtain ⟨w₁, w₂, hleft, hright, htwo, hsum, hprod⟩ := quadratic_root_data h
  have hmid := hright.trans htwo
  have hone := hleft.trans hmid
  let pRoots : Multiset ℝ := ([rMinus (middleW x), -1, rPlus (middleW x), 0] : List ℝ)
  let qRoots : Multiset ℝ := ([rMinus w₁, rMinus w₂, rPlus w₂, rPlus w₁, 0] : List ℝ)
  have hp : reducedP x = Polynomial.C (A x) * Polynomial.ofMultiset pRoots := by
    rw [reducedP_factor h, reciprocalQuadratic_factor hmid]
    simp [Polynomial.ofMultiset_apply, pRoots, sub_neg_eq_add]
    ring
  have hq : reducedQ x = Polynomial.C (C x) * Polynomial.ofMultiset qRoots := by
    rw [reducedQ_factor hsum hprod, reciprocalQuadratic_factor hone, reciprocalQuadratic_factor htwo]
    simp [Polynomial.ofMultiset_apply, qRoots]
    ring
  refine ⟨?_, ?_, rMinus w₁, rMinus (middleW x), rMinus w₂,
    rPlus w₂, rPlus (middleW x), rPlus w₁, ?_⟩
  · rw [hp, Polynomial.natDegree_C_mul h.A_pos.ne', degree_ofMultiset]
    rfl
  · rw [hq, Polynomial.natDegree_C_mul h.C_pos.ne', degree_ofMultiset]
    rfl
  · exact ⟨rMinus_lt_rMinus hleft hmid, rMinus_lt_rMinus hright htwo,
      rMinus_lt_neg_one htwo, (rPlus_bounds htwo).1, rPlus_lt_rPlus hright htwo,
      rPlus_lt_rPlus hleft hmid, (rPlus_bounds hone).2,
      by rw [hp, Polynomial.roots_C_mul _ h.A_pos.ne', Polynomial.roots_ofMultiset],
      by rw [hq, Polynomial.roots_C_mul _ h.C_pos.ne', Polynomial.roots_ofMultiset]⟩

theorem reduced_interlaces_parameter {b : ℝ} (hb : b ≠ -1) :
    InterlaceAtZero (reducedP (reducedParameter b)) (reducedQ (reducedParameter b)) :=
  reduced_interlaces (signs_parameter hb)

theorem reduced_interlaces_at_neg_two : InterlaceAtZero (reducedP (-4)) (reducedQ (-4)) := by
  simpa only [parameter_at_neg_two] using reduced_interlaces_parameter (b := -2) (by norm_num)

theorem reduced_interlaces_at_zero : InterlaceAtZero (reducedP 0) (reducedQ 0) := by
  simpa only [parameter_at_zero] using reduced_interlaces_parameter (b := 0) (by norm_num)

end
end Hurwitz
