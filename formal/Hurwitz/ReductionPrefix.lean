import Hurwitz.Reduction

/-! Restriction of bounded execution to an invariant prefix of vertices. -/

namespace Hurwitz.Reduction

open Equiv MatchingWords Paths
open scoped BigOperators

variable {n k : ℕ}

def prefixEquiv (hk : k ≤ n) : Fin k ≃ {x : Fin n // x.val < k} where
  toFun i := ⟨i.castLE hk,i.isLt⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

def restrictPrefix (hk : k ≤ n) (m : Perm (Fin n))
    (hm : ∀ i : Fin n, (m i).val < k ↔ i.val < k) : Perm (Fin k) :=
  (prefixEquiv hk).symm.permCongrHom (m.subtypePerm hm)

theorem restrictPrefix_comm (hk : k ≤ n) (m : Perm (Fin n))
    (hm : ∀ i : Fin n, (m i).val < k ↔ i.val < k) (i : Fin k) :
    m (i.castLE hk) = (restrictPrefix hk m hm i).castLE hk := by
  apply Fin.ext
  rfl

theorem outside_pair (hn : n = k+2) (top high : Fin n)
    (ht : top.val = k) (hh : high.val = k+1) (i : Fin n) (hi : k ≤ i.val) :
    i = top ∨ i = high := by
  have hi' := i.isLt
  by_cases h : i.val = k
  · exact Or.inl (Fin.ext (h.trans ht.symm))
  · apply Or.inr
    apply Fin.ext
    omega

theorem prefix_preserved_of_pair (hn : n = k+2) (m : Perm (Fin n)) (top high : Fin n)
    (ht : top.val = k) (hh : high.val = k+1) (h₁ : m top = high) (h₂ : m high = top) :
    ∀ i : Fin n, (m i).val < k ↔ i.val < k := by
  intro i
  constructor
  · intro hi
    by_contra! he
    rcases outside_pair hn top high ht hh i he with rfl | rfl
    · rw [h₁,hh] at hi
      omega
    · rw [h₂,ht] at hi
      omega
  · intro hi
    by_contra! he
    rcases outside_pair hn top high ht hh (m i) he with h | h
    · have heq := m.injective (h.trans h₂.symm)
      rw [heq,hh] at hi
      omega
    · have heq := m.injective (h.trans h₁.symm)
      rw [heq,ht] at hi
      omega

theorem above_prefix_agree_of_pair (hn : n = k+2) (s m : Perm (Fin n)) (top high : Fin n)
    (ht : top.val = k) (hh : high.val = k+1)
    (hs₁ : s top = high) (hs₂ : s high = top) (hm₁ : m top = high) (hm₂ : m high = top) :
    ∀ i : Fin n, k ≤ i.val → m i = s i := by
  intro i hi
  rcases outside_pair hn top high ht hh i hi with rfl | rfl
  · exact hm₁.trans hs₁.symm
  · exact hm₂.trans hs₂.symm

private def castPair (hk : k ≤ n) : (Fin k × Fin k) ↪ Fin n × Fin n where
  toFun a := (a.1.castLE hk,a.2.castLE hk)
  inj' _ _ h := Prod.ext (Fin.ext (congrArg (fun z : Fin n × Fin n ↦ z.1.val) h))
    (Fin.ext (congrArg (fun z : Fin n × Fin n ↦ z.2.val) h))

private theorem allowed_castPair (hk : k ≤ n) (last : Option (Fin k)) (a : Fin k × Fin k) :
    Allowed (last.map (Fin.castLE hk)) (castPair hk a) ↔ Allowed last a := by
  cases last <;> rfl

theorem boundedSteps_map_prefix (hk : k ≤ n) {cap : ℕ} (hcap : cap ≤ k)
    (last : Option (Fin k)) :
    (boundedSteps cap last).map (castPair hk) = boundedSteps cap (last.map (Fin.castLE hk)) := by
  ext a
  rw [Finset.mem_map,mem_boundedSteps]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(allowed_castPair hk last z).mpr (mem_boundedSteps.mp hz).1,(mem_boundedSteps.mp hz).2⟩
  · rintro ⟨ha,hb⟩
    have h₂ := hb.trans_le hcap
    have h₁ := ha.1.1.trans h₂
    let z : Fin k × Fin k := (⟨a.1.val,h₁⟩,⟨a.2.val,h₂⟩)
    have hz : castPair hk z = a := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    refine ⟨z,mem_boundedSteps.mpr ⟨?_,hb⟩,hz⟩
    apply (allowed_castPair hk last z).mp
    rw [hz]
    exact ha

private theorem swap_castLE (hk : k ≤ n) (a b x : Fin k) :
    swap (a.castLE hk) (b.castLE hk) (x.castLE hk) = (swap a b x).castLE hk := by
  by_cases h₁ : x = a <;> by_cases h₂ : x = b <;>
    simp_all [Equiv.swap_apply_def]

private theorem rewire_castPair (hk : k ≤ n) (m : Perm (Fin n)) (m₀ : Perm (Fin k))
    (hm : ∀ i, m (i.castLE hk) = (m₀ i).castLE hk) (a : Fin k × Fin k) (i : Fin k) :
    rewire m (castPair hk a) (i.castLE hk) = (rewire m₀ a i).castLE hk := by
  simp only [rewire_apply]
  change swap (a.1.castLE hk) (a.2.castLE hk)
    (m (swap (a.1.castLE hk) (a.2.castLE hk) (i.castLE hk))) = _
  rw [swap_castLE, hm, swap_castLE]

private theorem rewire_outside (hk : k ≤ n) (m : Perm (Fin n)) (m₀ : Perm (Fin k))
    (hm : ∀ i, m (i.castLE hk) = (m₀ i).castLE hk) (a : Fin k × Fin k) (i : Fin n)
    (hi : k ≤ i.val) : rewire m (castPair hk a) i = m i := by
  have houtside : k ≤ (m i).val := by
    by_contra! he
    obtain ⟨j,hj⟩ := m₀.surjective (⟨(m i).val,he⟩ : Fin k)
    have hme : m (j.castLE hk) = m i := (hm j).trans (by rw [hj]; exact Fin.ext rfl)
    have hje := congrArg Fin.val (m.injective hme)
    have hjlt := j.isLt
    change j.val = i.val at hje
    omega
  have ha : k > (a.1.castLE hk).val := a.1.isLt
  have hb : k > (a.2.castLE hk).val := a.2.isLt
  rw [rewire_apply]
  change swap (a.1.castLE hk) (a.2.castLE hk) (m (swap (a.1.castLE hk) (a.2.castLE hk) i)) = _
  have hia : i ≠ a.1.castLE hk := by intro e; rw [e] at hi; omega
  have hib : i ≠ a.2.castLE hk := by intro e; rw [e] at hi; omega
  have hma : m i ≠ a.1.castLE hk := by intro e; rw [e] at houtside; omega
  have hmb : m i ≠ a.2.castLE hk := by intro e; rw [e] at houtside; omega
  rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hma hmb]

section Weighted

variable {R : Type*} [CommSemiring R]

private theorem stepWeight_castPair (b u : R) (hk : k ≤ n)
    (s m : Perm (Fin n)) (s₀ m₀ : Perm (Fin k))
    (hs : ∀ i, s (i.castLE hk) = (s₀ i).castLE hk) (hm : ∀ i, m (i.castLE hk) = (m₀ i).castLE hk)
    (last : Option (Fin k)) (a : Fin k × Fin k) :
    stepWeight b u s m (last.map (Fin.castLE hk)) (castPair hk a) =
      stepWeight b u s₀ m₀ last a := by
  have hflip := Charge.flip_map s₀ m₀ s m (Fin.castLEOrderEmb hk) hs hm a.1 a.2
  have hlast : last.map (Fin.castLE hk) = some (a.2.castLE hk) ↔ last = some a.2 := by
    cases last <;> simp
  unfold stepWeight
  change (b ^ Charge.flip s m (a.1.castLE hk) (a.2.castLE hk) *
      (if last.map (Fin.castLE hk) = some (a.2.castLE hk) then 1 else u)) = _
  change Charge.flip s m (a.1.castLE hk) (a.2.castLE hk) =
    Charge.flip s₀ m₀ a.1 a.2 at hflip
  simp only [hflip, hlast]

/-- If the two matchings agree outside the active width and commute with its
embedding, every bounded suffix has the same weighted sum on that prefix. -/
theorem boundedDP_prefix (b u : R) (hk : k ≤ n) (cutoff cap r : ℕ) (hcap : cap ≤ k)
    (s m : Perm (Fin n)) (s₀ m₀ : Perm (Fin k))
    (hs : ∀ i, s (i.castLE hk) = (s₀ i).castLE hk) (hm : ∀ i, m (i.castLE hk) = (m₀ i).castLE hk)
    (hout : ∀ i : Fin n, k ≤ i.val → m i = s i)
    (last : Option (Fin k)) (joined : Bool) :
    boundedDP b u s cutoff cap r m (last.map (Fin.castLE hk)) joined =
      boundedDP b u s₀ cutoff cap r m₀ last joined := by
  induction r generalizing m m₀ last joined with
  | zero =>
    have he : m = s ↔ m₀ = s₀ := by
      constructor
      · intro he
        apply Equiv.ext
        intro i
        exact (Fin.castLEEmb hk).injective ((hm i).symm.trans ((congrArg (· (i.castLE hk)) he).trans (hs i)))
      · intro he
        apply Equiv.ext
        intro i
        by_cases hi : i.val < k
        · let j : Fin k := ⟨i.val,hi⟩
          have hj : j.castLE hk = i := Fin.ext rfl
          rw [← hj, hm, hs, he]
        · exact hout i (by omega)
    simp [boundedDP, he]
  | succ r ih =>
    rw [boundedDP, boundedDP, ← boundedSteps_map_prefix hk hcap last, Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [stepWeight_castPair b u hk s m s₀ m₀ hs hm last a]
    have hm' := rewire_castPair hk m m₀ hm a
    have hout' (i : Fin n) (hi : k ≤ i.val) :
        rewire m (castPair hk a) i = s i :=
      (rewire_outside hk m m₀ hm a i hi).trans (hout i hi)
    exact congrArg (stepWeight b u s₀ m₀ last a * ·)
      (ih _ _ hm' hout' (some a.2) (joined || crossing cutoff a))

end Weighted

end Hurwitz.Reduction
