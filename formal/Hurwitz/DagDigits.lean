import Hurwitz.ReductionDag
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Recovery of bivariate word coefficients from a proved packed value and a
proved total path count. The count bounds every nonnegative coefficient. -/

namespace Hurwitz.Dag

open scoped BigOperators

def packDigits (base : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | len+1, digit => digit 0 + base * packDigits base len (fun i ↦ digit (i+1))

theorem packDigits_eq_sum (base len : ℕ) (digit : ℕ → ℕ) :
    packDigits base len digit = ∑ i ∈ Finset.range len, digit i * base ^ i := by
  induction len generalizing digit with
  | zero => simp [packDigits]
  | succ k ih =>
    rw [packDigits, ih, Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
    rw [Nat.add_comm (digit 0)]
    congr 1
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [pow_succ]
    ac_rfl

theorem digits_eq_of_pack_eq {base len : ℕ} (hb : 0 < base) {a b : ℕ → ℕ}
    (ha : ∀ i < len, a i < base) (hb' : ∀ i < len, b i < base)
    (he : packDigits base len a = packDigits base len b) :
    ∀ i < len, a i = b i := by
  induction len generalizing a b with
  | zero => omega
  | succ k ih =>
    have h₀ := congrArg (fun x ↦ x % base) he
    simp [packDigits, Nat.mod_eq_of_lt (ha 0 (by omega)), Nat.mod_eq_of_lt (hb' 0 (by omega))] at h₀
    rw [packDigits, packDigits, h₀] at he
    have ht := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      exact ih (fun j hj ↦ ha (j+1) (by omega)) (fun j hj ↦ hb' (j+1) (by omega)) ht i (by omega)

section WordDigits

open Equiv MatchingWords WordWeights

private theorem executionFlips_le_length {V : Type*} [Fintype V] [LinearOrder V]
    (s m : Perm V) (xs : List (V × V)) : executionFlips s m xs ≤ xs.length := by
  induction xs generalizing m with
  | nil => simp [executionFlips]
  | cons a xs ih =>
    have hf : Charge.flip s m a.1 a.2 ≤ 1 := by
      unfold Charge.flip
      split <;> decide
    simp only [executionFlips, List.length_cons]
    have := ih (rewire m a)
    omega

private theorem hive_le_length {V : Type*} [DecidableEq V] (xs : List (V × V)) :
    hive xs ≤ xs.length := by
  unfold hive
  simpa only [List.length_map] using List.toFinset_card_le (xs.map Prod.snd)

variable {n r : ℕ} (s m : Perm (Fin n)) (cutoff : ℕ)

private def wordCode (w : ExecWords n s m cutoff r) : ℕ :=
  executionFlips s m w.val + (r+1) * hive w.val

private theorem wordCode_div (w : ExecWords n s m cutoff r) :
    wordCode s m cutoff w / (r+1) = hive w.val := by
  have hflip := executionFlips_le_length s m w.val
  rw [w.property.1] at hflip
  simp [wordCode, Nat.add_mul_div_left, Nat.div_eq_of_lt (show executionFlips s m w.val < r+1 by omega)]

private theorem wordCode_mod (w : ExecWords n s m cutoff r) :
    wordCode s m cutoff w % (r+1) = executionFlips s m w.val := by
  have hflip := executionFlips_le_length s m w.val
  rw [w.property.1] at hflip
  simp [wordCode, Nat.mod_eq_of_lt (show executionFlips s m w.val < r+1 by omega)]

private theorem wordCode_lt (w : ExecWords n s m cutoff r) :
    wordCode s m cutoff w < (r+1)^2 := by
  have hflip := executionFlips_le_length s m w.val
  have hhive := hive_le_length w.val
  rw [w.property.1] at hflip hhive
  unfold wordCode
  calc
    _ ≤ r + (r+1)*r := Nat.add_le_add hflip (Nat.mul_le_mul_left _ hhive)
    _ < (r+1)^2 := by
      rw [pow_two, Nat.mul_add, Nat.mul_one]
      omega

noncomputable def wordDigits (i : ℕ) : ℕ :=
  (Finset.univ.filter fun w : ExecWords n s m cutoff r ↦ wordCode s m cutoff w = i).card

theorem wordDigits_le_card (i : ℕ) :
    wordDigits (r := r) s m cutoff i ≤ Fintype.card (ExecWords n s m cutoff r) := by
  simpa only [wordDigits, Finset.card_univ] using Finset.card_filter_le (s := Finset.univ)
    (p := fun w : ExecWords n s m cutoff r ↦ wordCode s m cutoff w = i)

private theorem sum_wordCode {R : Type*} [CommSemiring R] (f : ℕ → R) :
    (∑ w : ExecWords n s m cutoff r, f (wordCode s m cutoff w)) =
      ∑ i ∈ Finset.range ((r+1)^2), (wordDigits (r := r) s m cutoff i : R) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.range ((r+1)^2))
    (g := wordCode (r := r) s m cutoff) (fun w _ ↦ Finset.mem_range.mpr (wordCode_lt s m cutoff w)) f]
  simp [wordDigits, Finset.sum_const, nsmul_eq_mul]

theorem card_eq_execSum_one :
    Fintype.card (ExecWords n s m cutoff r) = execSum (1 : ℕ) 1 n s m cutoff r := by
  simp [execSum]

theorem packed_eq_execSum (base : ℕ) :
    packDigits base ((r+1)^2) (wordDigits (r := r) s m cutoff) =
      execSum base (base^(r+1)) n s m cutoff r := by
  have he := sum_wordCode (r := r) s m cutoff (fun i ↦ base^i)
  change (∑ w : ExecWords n s m cutoff r, base ^ wordCode s m cutoff w) =
    ∑ i ∈ Finset.range ((r+1)^2), wordDigits (r := r) s m cutoff i * base ^ i at he
  rw [packDigits_eq_sum, ← he]
  unfold execSum
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  rw [wordCode, pow_add, pow_mul]

theorem execSum_eq_digit_sum {R : Type*} [CommSemiring R] (b u : R) :
    execSum b u n s m cutoff r =
      ∑ i ∈ Finset.range ((r+1)^2), (wordDigits (r := r) s m cutoff i : R) *
        (b^(i%(r+1)) * u^(i/(r+1))) := by
  rw [← sum_wordCode s m cutoff (fun i ↦ b^(i%(r+1)) * u^(i/(r+1)))]
  unfold execSum
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  rw [wordCode_mod, wordCode_div]

/-- Each digit of the checked packed word sum is the cardinality of its
corresponding bivariate monomial's word fiber. -/
theorem wordDigits_of_packed {base : ℕ} (hbase : 0 < base) (digit : ℕ → ℕ)
    (hd : ∀ i < (r+1)^2, digit i < base)
    (hc : execSum (1 : ℕ) 1 n s m cutoff r < base)
    (hp : packDigits base ((r+1)^2) digit = execSum base (base^(r+1)) n s m cutoff r) :
    ∀ i < (r+1)^2, wordDigits (r := r) s m cutoff i = digit i := by
  have ha (i : ℕ) : wordDigits (r := r) s m cutoff i < base := by
    apply lt_of_le_of_lt (wordDigits_le_card s m cutoff i)
    rwa [card_eq_execSum_one s m cutoff]
  exact digits_eq_of_pack_eq hbase (fun i _ ↦ ha i) hd
    ((packed_eq_execSum s m cutoff base).trans hp.symm)

/-- Interpreting the checked digits at arbitrary variables gives the word sum. -/
theorem execSum_of_packed {R : Type*} [CommSemiring R] (b u : R)
    {base : ℕ} (hbase : 0 < base) (digit : ℕ → ℕ)
    (hd : ∀ i < (r+1)^2, digit i < base)
    (hc : execSum (1 : ℕ) 1 n s m cutoff r < base)
    (hp : packDigits base ((r+1)^2) digit = execSum base (base^(r+1)) n s m cutoff r) :
    execSum b u n s m cutoff r =
      ∑ i ∈ Finset.range ((r+1)^2), (digit i : R) * (b^(i%(r+1)) * u^(i/(r+1))) := by
  have he := wordDigits_of_packed s m cutoff hbase digit hd hc hp
  rw [execSum_eq_digit_sum]
  exact Finset.sum_congr rfl (fun i hi ↦ by rw [he i (Finset.mem_range.mp hi)])

end WordDigits

end Hurwitz.Dag
