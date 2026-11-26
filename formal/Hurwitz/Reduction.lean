import Hurwitz.Paths

/-! Separate the unused upper bound from the last used endpoint, then split
the fixed-domain recurrence into swaps at the top and a lower-width branch. -/

namespace Hurwitz.Reduction

open Equiv MatchingWords Paths
open scoped BigOperators

variable {n : ℕ}

def boundedSteps (cap : ℕ) (last : Option (Fin n)) : Finset (Fin n × Fin n) :=
  (nextSteps last).filter (fun a ↦ a.2.val < cap)

@[simp] theorem mem_boundedSteps {cap : ℕ} {last : Option (Fin n)} {a : Fin n × Fin n} :
    a ∈ boundedSteps cap last ↔ Allowed last a ∧ a.2.val < cap := by
  simp [boundedSteps]

def lastAt (top : Fin n) (used : Bool) : Option (Fin n) :=
  if used then some top else none

def topSteps (top : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun a ↦ a.2 = top ∧ a.1 < top)

@[simp] theorem mem_topSteps {top : Fin n} {a : Fin n × Fin n} :
    a ∈ topSteps top ↔ a.2 = top ∧ a.1 < top := by
  simp [topSteps]

theorem boundedSteps_split (top : Fin n) (heven : top.val % 2 = 0) (used : Bool) :
    boundedSteps (top.val + 2) (lastAt top used) =
      topSteps top ∪ boundedSteps top.val none := by
  ext a
  simp only [mem_boundedSteps, Finset.mem_union, mem_topSteps, Allowed, executionStep]
  constructor
  · rintro ⟨⟨⟨hl, hp⟩,_⟩,hc⟩
    have htop : a.2.val ≤ top.val := by omega
    rcases lt_or_eq_of_le htop with h | h
    · exact Or.inr ⟨⟨⟨hl,hp⟩,trivial⟩,h⟩
    · have hh := Fin.ext h
      exact Or.inl ⟨hh,hh ▸ hl⟩
  · rintro (⟨ha,hb⟩ | ⟨⟨⟨ha,hb⟩,_⟩,hc⟩)
    · rw [ha]
      exact ⟨⟨⟨hb,heven⟩,by cases used <;> simp [lastAt, Below, ha]⟩,by omega⟩
    · have hle : a.2 ≤ top := Fin.le_iff_val_le_val.mpr hc.le
      exact ⟨⟨⟨ha,hb⟩,by cases used <;> simp [lastAt, Below, hle]⟩,by omega⟩

theorem topSteps_disjoint_lower (top : Fin n) :
    Disjoint (topSteps top) (boundedSteps top.val none) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have hlt := (mem_boundedSteps.mp hb).2
  rw [(mem_topSteps.mp ha).1] at hlt
  exact lt_irrefl _ hlt

def topStepEmbedding (top : Fin n) : Fin top.val ↪ Fin n × Fin n where
  toFun i := (i.castLE top.isLt.le, top)
  inj' _ _ h := Fin.ext (congrArg (fun a : Fin n × Fin n ↦ a.1.val) h)

theorem topSteps_eq_map (top : Fin n) :
    topSteps top = Finset.univ.map (topStepEmbedding top) := by
  ext a
  rw [mem_topSteps, Finset.mem_map]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨a.1.val,h₂⟩,Finset.mem_univ _,Prod.ext (Fin.ext rfl) h₁.symm⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨rfl,i.isLt⟩

section Weighted

variable {R : Type*} [CommSemiring R]

def boundedDP (b u : R) (s : Perm (Fin n)) (cutoff cap : ℕ) :
    ℕ → Perm (Fin n) → Option (Fin n) → Bool → R
  | 0, m, _, joined => if m = s ∧ joined = true then 1 else 0
  | r + 1, m, last, joined =>
    ∑ a ∈ boundedSteps cap last, stepWeight b u s m last a *
      boundedDP b u s cutoff cap r (rewire m a) (some a.2) (joined || crossing cutoff a)

theorem boundedDP_eq_dp_of_le (b u : R) (s : Perm (Fin n)) (cutoff cap r : ℕ)
    (hle : n ≤ cap) (m : Perm (Fin n)) (last : Option (Fin n)) (joined : Bool) :
    boundedDP b u s cutoff cap r m last joined = dp b u s cutoff r m last joined := by
  induction r generalizing m last joined with
  | zero => rfl
  | succ r ih =>
    have he : boundedSteps cap last = nextSteps last := by
      ext a
      simp [(a.2.isLt.trans_le hle)]
    rw [boundedDP, dp_succ, he]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (stepWeight b u s m last a * ·) (ih _ _ _)

theorem boundedDP_eq_dp_of_last_lt (b u : R) (s : Perm (Fin n)) (cutoff cap r : ℕ)
    (m : Perm (Fin n)) (last : Fin n) (hcap : last.val < cap) (joined : Bool) :
    boundedDP b u s cutoff cap r m (some last) joined = dp b u s cutoff r m (some last) joined := by
  induction r generalizing m last joined with
  | zero => rfl
  | succ r ih =>
    have he : boundedSteps cap (some last) = nextSteps (some last) := by
      ext a
      simp only [mem_boundedSteps, mem_nextSteps, and_iff_left_iff_imp]
      intro ha
      exact (show a.2.val ≤ last.val from ha.2).trans_lt hcap
    rw [boundedDP, dp_succ, he]
    exact Finset.sum_congr rfl fun a ha ↦ congrArg (stepWeight b u s m (some last) a * ·)
      (ih _ _ ((show a.2.val ≤ last.val from (mem_nextSteps.mp ha).2).trans_lt hcap) _)

theorem boundedDP_succ_of_small (b u : R) (s m : Perm (Fin n)) (cutoff cap r : ℕ)
    (hcap : cap ≤ 2) (last : Option (Fin n)) (joined : Bool) :
    boundedDP b u s cutoff cap (r+1) m last joined = 0 := by
  rw [boundedDP]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  obtain ⟨⟨⟨hl,hp⟩,_⟩,hc⟩ := mem_boundedSteps.mp ha
  omega

theorem boundedDP_zero_of_pair_mismatch (b u : R) (s m : Perm (Fin n)) (cutoff cap r : ℕ)
    (last : Option (Fin n)) (joined : Bool) (i j : Fin n)
    (hi : cap ≤ i.val) (hj : cap ≤ j.val) (hs : s i = j) (hm : m i ≠ j) :
    boundedDP b u s cutoff cap r m last joined = 0 := by
  induction r generalizing m last joined with
  | zero =>
    have hne : m ≠ s := fun e ↦ hm (e ▸ hs)
    simp [boundedDP, hne]
  | succ r ih =>
    rw [boundedDP]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hlarge := (mem_boundedSteps.mp ha).2
    have hsmall := (mem_boundedSteps.mp ha).1.1.1.trans hlarge
    have hi₁ : i ≠ a.1 := fun e ↦ Nat.not_lt_of_ge hi (e ▸ hsmall)
    have hi₂ : i ≠ a.2 := fun e ↦ Nat.not_lt_of_ge hi (e ▸ hlarge)
    have hj₁ : j ≠ a.1 := fun e ↦ Nat.not_lt_of_ge hj (e ▸ hsmall)
    have hj₂ : j ≠ a.2 := fun e ↦ Nat.not_lt_of_ge hj (e ▸ hlarge)
    have he : rewire m a i = j ↔ m i = j :=
      execute_pair_iff_of_avoids m [a] i j (by
        intro z hz
        obtain rfl := List.mem_singleton.mp hz
        exact ⟨hi₁,hi₂,hj₁,hj₂⟩)
    rw [ih _ _ _ (hm ∘ he.mp), mul_zero]

private theorem stepWeight_lower (b u : R) (s m : Perm (Fin n)) (top : Fin n)
    (used : Bool) (a : Fin n × Fin n) (ha : a.2.val < top.val) :
    stepWeight b u s m (lastAt top used) a = stepWeight b u s m none a := by
  cases used
  · rfl
  · have hn : top ≠ a.2 := fun he ↦ (ne_of_lt ha) (congrArg Fin.val he).symm
    simp [lastAt, stepWeight, hn]

theorem stepWeight_top (b u : R) (s m : Perm (Fin n)) (top : Fin n)
    (used : Bool) (a : Fin n × Fin n) (ha : a.2 = top) :
    stepWeight b u s m (lastAt top used) a =
      b ^ Charge.flip s m a.1 a.2 * (if used then 1 else u) := by
  cases used <;> simp [lastAt, stepWeight, ha]

theorem boundedDP_split (b u : R) (s m : Perm (Fin n)) (cutoff r : ℕ)
    (top : Fin n) (heven : top.val % 2 = 0) (used joined : Bool) :
    boundedDP b u s cutoff (top.val+2) (r+1) m (lastAt top used) joined =
      (∑ a ∈ topSteps top, stepWeight b u s m (lastAt top used) a *
        boundedDP b u s cutoff (top.val+2) r (rewire m a) (some a.2) (joined || crossing cutoff a)) +
      boundedDP b u s cutoff top.val (r+1) m none joined := by
  conv_lhs => rw [boundedDP, boundedSteps_split top heven used, Finset.sum_union (topSteps_disjoint_lower top)]
  congr 1
  rw [boundedDP]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hlt := (mem_boundedSteps.mp ha).2
  rw [stepWeight_lower b u s m top used a hlt,
    boundedDP_eq_dp_of_last_lt b u s cutoff _ _ _ _ (by omega),
    boundedDP_eq_dp_of_last_lt b u s cutoff _ _ _ _ hlt]

/-- If the standard terminal state pairs the two highest labels, a suffix
with no swap at that layer can occur only when the pair is already matched. -/
theorem boundedDP_split_paired (b u : R) (s m : Perm (Fin n)) (cutoff r : ℕ)
    (top high : Fin n) (heven : top.val % 2 = 0) (hhigh : top.val + 1 = high.val)
    (hs : s top = high) (used joined : Bool) :
    boundedDP b u s cutoff (top.val+2) (r+1) m (lastAt top used) joined =
      (∑ a ∈ topSteps top, stepWeight b u s m (lastAt top used) a *
        boundedDP b u s cutoff (top.val+2) r (rewire m a) (some a.2) (joined || crossing cutoff a)) +
      (if m top = high then boundedDP b u s cutoff top.val (r+1) m none joined else 0) := by
  rw [boundedDP_split b u s m cutoff r top heven used joined]
  by_cases hm : m top = high
  · rw [if_pos hm]
  · rw [if_neg hm, boundedDP_zero_of_pair_mismatch b u s m cutoff top.val (r+1) none joined
      top high le_rfl (by omega) hs hm]

end Weighted

end Hurwitz.Reduction
