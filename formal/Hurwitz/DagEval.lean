import Hurwitz.Dag

namespace Hurwitz.Dag

def rank (s : State) : Nat := s.remaining + s.partners.size

theorem successor_rank_lt {cutoff : Nat} {s : State} {e : Step}
    (he : e ∈ successors cutoff s) : rank e.state < rank s := by
  obtain ⟨hr, hn, hd | hs⟩ := (mem_successors_iff cutoff s e).mp he
  · obtain ⟨_, rfl⟩ := hd
    simp [rank, deleteStep, top]
    omega
  · obtain ⟨i, _, rfl⟩ := hs
    simp [rank, swapStep, swapPartners]
    omega

/-- Evaluate all paths of the compressed graph by a terminal contribution
and a map giving the weight operation for each individual step. -/
def evaluate {A : Type*} [AddMonoid A] (cutoff : Nat) (finish : State → A)
    (weight : Step → A → A) (s : State) : A :=
  finish s + ((successors cutoff s).attach.map fun e ↦
    weight e.val (evaluate cutoff finish weight e.val.state)).sum
termination_by rank s
decreasing_by exact successor_rank_lt e.property

theorem evaluate_step {A : Type*} [AddMonoid A] (cutoff : Nat) (finish : State → A)
    (weight : Step → A → A) (s : State) :
    evaluate cutoff finish weight s = finish s + ((successors cutoff s).map fun e ↦
      weight e (evaluate cutoff finish weight e.state)).sum := by
  rw [evaluate]
  simp only [List.map_subtype, List.unattach_attach]

def pathCount (cutoff : Nat) : State → Nat := evaluate cutoff terminal (fun _ x ↦ x)

def pathPacked (cutoff stride : Nat) : State → Nat :=
  evaluate cutoff terminal (fun e ↦ shifted stride e.flip e.hive)

theorem pathCount_step (cutoff : Nat) (s : State) :
    pathCount cutoff s = countStep cutoff (pathCount cutoff) s := by
  exact evaluate_step cutoff terminal (fun _ x ↦ x) s

theorem pathPacked_step (cutoff stride : Nat) (s : State) :
    pathPacked cutoff stride s = packedStep cutoff stride (pathPacked cutoff stride) s := by
  exact evaluate_step cutoff terminal (fun e ↦ shifted stride e.flip e.hive) s

/-- Each row checked by the kernel agrees with the well-founded computation
of the unweighted and packed weighted path sums. -/
theorem table_matches_evaluation {cutoff stride : Nat} {rows : Array Row}
    (h : tableOK cutoff stride rows = true) (i : Nat) (hi : i < rows.size) :
    (getRow rows i).count = pathCount cutoff (getRow rows i).state ∧
      (getRow rows i).packed = pathPacked cutoff stride (getRow rows i).state :=
  values_agree h _ _ (pathCount_step cutoff) (pathPacked_step cutoff stride) i hi

#print axioms successor_rank_lt
#print axioms evaluate_step
#print axioms table_matches_evaluation

end Hurwitz.Dag
