import Hurwitz.Dag

namespace Hurwitz.Dag

open Equiv Equiv.Perm

private def scan (f : Nat → Nat) (x k : Nat) : Nat × Nat :=
  (List.range k).foldl (fun (j, hi) _ ↦ (f j, max hi (f j))) (x, x)

private theorem scan_succ (f : Nat → Nat) (x k : Nat) :
    scan f x (k + 1) = (f (scan f x k).1, max (scan f x k).2 (f (scan f x k).1)) := by
  simp [scan, List.range_succ, List.foldl_append]

private theorem scan_fst (f : Nat → Nat) (x k : Nat) : (scan f x k).1 = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scan_succ, ih, Function.iterate_succ_apply']

private theorem scan_snd_le_iff (f : Nat → Nat) (x k b : Nat) :
    (scan f x k).2 ≤ b ↔ ∀ j ≤ k, f^[j] x ≤ b := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan_succ, scan_fst, sup_le_iff, ih]
    constructor
    · rintro ⟨hl, hh⟩ j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · exact hl _ (Nat.lt_succ_iff.mp hj)
      · simpa only [Function.iterate_succ_apply'] using hh
    · intro h
      exact ⟨fun j hj ↦ h _ (hj.trans (Nat.le_succ _)), by
        simpa only [Function.iterate_succ_apply'] using h (k + 1) le_rfl⟩

private theorem bounded_cycle {n : Nat} {r : Perm (Fin n)} {x y : Fin n}
    (h : r.SameCycle x y) : ∃ j < n, (r ^ j) x = y := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  by_cases hx : r x = x
  · exact ⟨0, x.pos, by rw [pow_apply_eq_self_of_apply_eq_self hx] at hi; simpa using hi⟩
  · let d := (r.cycleOf x).support.card
    have hd : 2 ≤ d := two_le_card_support_cycleOf_iff.mpr hx
    have hn : d ≤ n := by simpa [d] using Finset.card_le_univ (r.cycleOf x).support
    exact ⟨i % d, (Nat.mod_lt _ (by omega)).trans_le hn,
      (pow_mod_card_support_cycleOf_self_apply r i x).trans hi⟩

/-- The finite scan in the array checker finds the maximum of the actual
permutation orbit. The `n` observations include the starting point. -/
theorem peak_eq_charge_peak {n : Nat} {p : Array Nat} (hsz : p.size = n)
    (s t : Perm (Fin n)) (hs : ∀ x, standard x.val = (s x).val)
    (ht : ∀ x, partner p x.val = (t x).val) (x : Fin n) :
    peak p x.val = (Hurwitz.Charge.peak (s * t) x).val := by
  let f := fun j ↦ standard (partner p j)
  let r := s * t
  have commutes (j : Nat) : ∀ y : Fin n, f^[j] y.val = ((r ^ j) y).val := by
    induction j with
    | zero => intro y; simp
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, pow_succ', Perm.mul_apply]
      dsimp [f, r]
      rw [ht, hs]
  change (scan f x.val (p.size - 1)).2 = (Hurwitz.Charge.peak r x).val
  rw [hsz]
  let q := Hurwitz.Charge.peak r x
  apply le_antisymm
  · apply (scan_snd_le_iff f x.val (n - 1) q.val).2
    intro j _
    rw [commutes]
    exact Finset.le_max' (Hurwitz.Charge.orbit r x) _ (by
      simp [Hurwitz.Charge.orbit, SameCycle.rfl.pow_right])
  · obtain ⟨j, hj, hq⟩ := bounded_cycle (Hurwitz.Charge.peak_mem r x)
    have hj' : j ≤ n - 1 := by omega
    have h := (scan_snd_le_iff f x.val (n - 1) _).1 (le_refl _) j hj'
    simpa only [commutes, hq] using h

theorem positive_eq_canonical {n : Nat} {p : Array Nat} (hsz : p.size = n)
    (s t : Perm (Fin n)) (hs : ∀ x, standard x.val = (s x).val)
    (ht : ∀ x, partner p x.val = (t x).val) (x : Fin n) :
    positive p x.val = Hurwitz.Charge.canonical s t x := by
  simp only [positive, Hurwitz.Charge.canonical, hs,
    peak_eq_charge_peak hsz s t hs ht, Fin.lt_def]

theorem swapStep_flip_eq_charge {n cutoff : Nat} (st : State) (hsz : st.partners.size = n)
    (s t : Perm (Fin n)) (hs : ∀ x, standard x.val = (s x).val)
    (ht : ∀ x, partner st.partners x.val = (t x).val) (i j : Fin n)
    (hj : j.val = top st) : (swapStep cutoff st i.val).flip = Hurwitz.Charge.flip s t i j := by
  simp only [swapStep, ← hj, positive_eq_canonical hsz s t hs ht, Hurwitz.Charge.flip]

#print axioms peak_eq_charge_peak
#print axioms positive_eq_canonical
#print axioms swapStep_flip_eq_charge

end Hurwitz.Dag
