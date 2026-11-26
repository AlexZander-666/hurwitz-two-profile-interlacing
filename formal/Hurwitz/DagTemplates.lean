import Hurwitz.DagRowProof

/-! For a fixed active matching, the successor partners and flip charges
are independent of the remaining length and the two Boolean flags. -/

namespace Hurwitz.Dag

def template (cutoff : Nat) (p : Array Nat) : List Step :=
  successors cutoff ⟨p, 1, false, false⟩

def stamp (s : State) (e : Step) : Step :=
  if e.label = 0 then
    ⟨0, ⟨e.state.partners, s.remaining, false, s.crossed⟩, e.flip, 0⟩
  else
    ⟨e.label, ⟨e.state.partners, s.remaining - 1, true, s.crossed || e.state.crossed⟩,
      e.flip, if s.used then 0 else 1⟩

def completedSteps (s : State) (ts : List Step) : List Step :=
  if s.remaining = 0 then [] else ts.map (stamp s)

theorem successors_eq_completedSteps (cutoff : Nat) (s : State) :
    successors cutoff s = completedSteps s (template cutoff s.partners) := by
  by_cases hr : s.remaining = 0
  · simp [hr, successors, completedSteps]
  by_cases hn : s.partners.size ≤ 2
  · simp [hn, successors, completedSteps, template]
  simp only [completedSteps, template, successors, hr, hn, or_self, if_false,
    Nat.one_ne_zero, List.map_append, List.map_map]
  congr 1
  change (if partner s.partners (top s) = top s + 1 then [deleteStep s] else []) =
    (if partner s.partners (top s) = top s + 1 then
      [deleteStep ⟨s.partners, 1, false, false⟩] else []).map (stamp s)
  by_cases hp : partner s.partners (top s) = top s + 1
  · rw [if_pos hp, if_pos hp]
    rfl
  · rw [if_neg hp, if_neg hp]
    rfl

def checkTemplateRow (stride : Nat) (d : Datum) (ts : List Step)
    (children : List Datum) : Bool :=
  let steps := completedSteps d.state ts
  validState stride d.state &&
    decide (steps.map Step.state = children.map Datum.state) &&
    decide (d.count = terminal d.state + (children.map Datum.count).sum ∧ d.count < 2^64) &&
    decide (d.packed = terminal d.state + ((steps.zip children).map
      (fun (step, child) ↦ shifted stride step.flip step.hive child.packed)).sum)

theorem certifyTemplateRow {cutoff stride : Nat} {d : Datum} {ts : List Step}
    {children : List Datum} (ht : template cutoff d.state.partners = ts)
    (ok : checkTemplateRow stride d ts children = true)
    (verified : ChildrenVerified cutoff stride children) : Verified cutoff stride d := by
  apply certifyRow (children := children) _ verified
  simpa only [checkRow, successors_eq_completedSteps, ht, checkTemplateRow] using ok

theorem certifyTerminalRow {cutoff stride : Nat} {d : Datum} {children : List Datum}
    (hr : d.state.remaining = 0)
    (ok : checkTemplateRow stride d [] children = true)
    (verified : ChildrenVerified cutoff stride children) : Verified cutoff stride d := by
  apply certifyRow (children := children) _ verified
  simpa only [checkRow, successors_eq_completedSteps, completedSteps, hr, if_true, checkTemplateRow] using ok

end Hurwitz.Dag
