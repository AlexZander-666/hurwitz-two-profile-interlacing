import Hurwitz.DagEval

/-! A local certificate rule for a DAG presented as a topologically ordered
sequence of rows. Children are linked by their exact states and certified values. -/

namespace Hurwitz.Dag

structure Datum where
  state : State
  count : Nat
  packed : Nat

def Verified (cutoff stride : Nat) (d : Datum) : Prop :=
  d.count = pathCount cutoff d.state ∧ d.packed = pathPacked cutoff stride d.state

def ChildrenVerified (cutoff stride : Nat) : List Datum → Prop
  | [] => True
  | child :: children => Verified cutoff stride child ∧ ChildrenVerified cutoff stride children

def checkRow (cutoff stride : Nat) (d : Datum) (children : List Datum) : Bool :=
  let successors := successors cutoff d.state
  validState stride d.state &&
    decide (successors.map Step.state = children.map Datum.state) &&
    decide (d.count = terminal d.state + (children.map Datum.count).sum ∧ d.count < 2^64) &&
    decide (d.packed = terminal d.state + ((successors.zip children).map
      (fun (step, child) ↦ shifted stride step.flip step.hive child.packed)).sum)

/-- Check the complete list of successors locally, then reuse the already
proved count and packed value for each child. -/
theorem certifyRow {cutoff stride : Nat} {d : Datum} {children : List Datum}
    (ok : checkRow cutoff stride d children = true)
    (verified : ChildrenVerified cutoff stride children) : Verified cutoff stride d := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, hs⟩, hc, _⟩, hp⟩ := ok
  let steps := successors cutoff d.state
  have agree (ss : List Step) (cs : List Datum)
      (hs : ss.map Step.state = cs.map Datum.state)
      (hv : ChildrenVerified cutoff stride cs) :
      (ss.map (fun e ↦ pathCount cutoff e.state)).sum = (cs.map Datum.count).sum ∧
      (ss.map (fun e ↦ shifted stride e.flip e.hive (pathPacked cutoff stride e.state))).sum =
      ((ss.zip cs).map (fun (step, child) ↦ shifted stride step.flip step.hive child.packed)).sum := by
    induction ss generalizing cs with
    | nil =>
      cases cs <;> simp_all
    | cons e es ih =>
      cases cs with
      | nil => simp at hs
      | cons d ds =>
        simp only [List.map_cons, List.cons.injEq] at hs
        obtain ⟨⟨hc, hp⟩, ht⟩ : Verified cutoff stride d ∧ ChildrenVerified cutoff stride ds := hv
        obtain ⟨hc', hp'⟩ := ih ds hs.2 ht
        simp only [List.map_cons, List.sum_cons, List.zip_cons_cons, hs.1, hc, hp, hc', hp', and_self]
  obtain ⟨ec, ep⟩ := agree steps children hs verified
  exact ⟨by rw [hc, pathCount_step, countStep, ec], by rw [hp, pathPacked_step, packedStep, ep]⟩

end Hurwitz.Dag
