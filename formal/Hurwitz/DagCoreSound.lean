import Hurwitz.DagCore
import Hurwitz.DagTemplates

/-! Relating the shared closed computation to the pre-existing weighted
matching recurrence. -/

namespace Hurwitz.DagCore

def State.toDag (s : State) : Dag.State :=
  ⟨s.partners, s.remaining, s.used, s.crossed⟩

def Step.toDag (e : Step) : Dag.Step :=
  ⟨e.label, e.state.toDag, e.flip, e.hive⟩

def Datum.toDag (d : Datum) : Dag.Datum :=
  ⟨d.state.toDag, d.count, d.packed⟩

theorem template_toDag (cutoff : Nat) (p : Array Nat) :
    Dag.template cutoff p = (template cutoff p).map Step.toDag := by
  unfold Dag.template template Dag.successors successors
  by_cases hsize : p.size ≤ 2
  · simp [hsize]
  by_cases hp : partner p (p.size - 2) = p.size - 2 + 1
  · simp only [partner] at hp
    simp [Dag.top, top, Dag.partner, partner, hp, hsize, Step.toDag, State.toDag,
      Dag.deleteStep, deleteStep, List.map_map]
    intro _ _
    rfl
  · simp only [partner] at hp
    simp [Dag.top, top, Dag.partner, partner, hp, hsize, Step.toDag, State.toDag,
      List.map_map]
    intro _ _
    rfl

theorem completedSteps_toDag (s : State) (ts : List Step) :
    Dag.completedSteps s.toDag (ts.map Step.toDag) = (completedSteps s ts).map Step.toDag := by
  by_cases hr : s.remaining = 0
  · simp [Dag.completedSteps, completedSteps, State.toDag, hr]
  simp only [Dag.completedSteps, completedSteps, State.toDag, hr, if_false, List.map_map]
  apply List.map_congr_left
  intro e _
  change Dag.stamp s.toDag e.toDag = (stamp s e).toDag
  by_cases hl : e.label = 0
  · simp [Dag.stamp, stamp, hl, Step.toDag, State.toDag]
  · simp [Dag.stamp, stamp, hl, Step.toDag, State.toDag]
    rfl

private theorem checkRow_toDag {stride : Nat} {d : Datum} {ts : List Step} {children : List Datum}
    (h : checkRow stride d ts children = true) :
    Dag.checkTemplateRow stride d.toDag (ts.map Step.toDag) (children.map Datum.toDag) = true := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hv, hstate⟩, hc⟩, hp⟩ := h
  have hsteps := completedSteps_toDag d.state ts
  change Dag.completedSteps d.toDag.state (ts.map Step.toDag) = _ at hsteps
  simp only [Dag.checkTemplateRow, Bool.and_eq_true, decide_eq_true_eq, hsteps]
  refine ⟨⟨⟨hv, ?_⟩, ?_⟩, ?_⟩
  · simp only [List.map_map, Function.comp_def, Step.toDag, Datum.toDag]
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map State.toDag) hstate
  · simp only [List.map_map]
    exact hc
  · rw [List.zip_map, List.map_map]
    exact hp

theorem certifyRow {cutoff stride : Nat} {d : Datum} {ts : List Step} {children : List Datum}
    (ht : template cutoff d.state.partners = ts)
    (ok : checkRow stride d ts children = true)
    (verified : Dag.ChildrenVerified cutoff stride (children.map Datum.toDag)) :
    Dag.Verified cutoff stride d.toDag := by
  apply Dag.certifyTemplateRow (children := children.map Datum.toDag) _ (checkRow_toDag ok) verified
  exact (template_toDag _ _).trans (congrArg (List.map Step.toDag) ht)

theorem certifyTerminal {cutoff stride : Nat} {d : Datum} {children : List Datum}
    (hr : d.state.remaining = 0)
    (ok : checkRow stride d [] children = true)
    (verified : Dag.ChildrenVerified cutoff stride (children.map Datum.toDag)) :
    Dag.Verified cutoff stride d.toDag :=
  Dag.certifyTerminalRow (children := children.map Datum.toDag) hr (checkRow_toDag ok) verified

end Hurwitz.DagCore
