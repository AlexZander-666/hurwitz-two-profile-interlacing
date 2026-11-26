import Hurwitz.DagCore

/-! The shared geometry gives definitionally identical child matching
arrays on the two sides. Check that structural equality directly, and
leave only the numerical obligations to Boolean reduction. -/

namespace Hurwitz.DagCore

def numericRow (stride : Nat) (d : Datum) (ts : List Step) (children : List Datum) : Bool :=
  let steps := completedSteps d.state ts
  validState stride d.state &&
    decide (d.count = terminal d.state + (children.map Datum.count).sum ∧ d.count < 2^64) &&
    decide (d.packed = terminal d.state + ((steps.zip children).map
      (fun (step, child) ↦ shifted stride step.flip step.hive child.packed)).sum)

theorem check_of_numeric {stride : Nat} {d : Datum} {ts : List Step} {children : List Datum}
    (shape : (completedSteps d.state ts).map Step.state = children.map Datum.state)
    (hc : numericRow stride d ts children = true) : checkRow stride d ts children = true := by
  simpa [checkRow, numericRow, shape] using hc

end Hurwitz.DagCore
