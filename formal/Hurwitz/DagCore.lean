/-! Computational definitions for closed kernel certificate rows. Their
agreement with the weighted matching DAG is proved in `DagCoreSound`. -/

namespace Hurwitz.DagCore

structure State where
  partners : Array Nat
  remaining : Nat
  used : Bool
  crossed : Bool
  deriving BEq, ReflBEq, LawfulBEq

structure Step where
  label : Nat
  state : State
  flip : Nat
  hive : Nat
  deriving BEq, ReflBEq, LawfulBEq

structure Datum where
  state : State
  count : Nat
  packed : Nat

def partner (p : Array Nat) (i : Nat) : Nat := p[i]?.getD 0

def standard (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1

def top (s : State) : Nat := s.partners.size - 2

def peak (p : Array Nat) (i : Nat) : Nat :=
  ((List.range (p.size - 1)).foldl (fun (j, hi) _ ↦
    let k := standard (partner p j)
    (k, max hi k)) (i, i)).2

def positive (p : Array Nat) (i : Nat) : Bool := decide (peak p (standard i) < peak p i)

def update (m : Nat → Nat) (i j v : Nat) : Nat :=
  if m i = j then m v
  else if v = i then m j
  else if v = j then m i
  else if v = m i then j
  else if v = m j then i
  else m v

def swapPartners (p : Array Nat) (i j : Nat) : Array Nat :=
  ((List.range p.size).map (update (partner p) i j)).toArray

def deleteStep (s : State) : Step :=
  ⟨0, ⟨s.partners.extract 0 (top s), s.remaining, false, s.crossed⟩, 0, 0⟩

def swapStep (cutoff : Nat) (s : State) (i : Nat) : Step :=
  let j := top s
  ⟨i + 1, ⟨swapPartners s.partners i j, s.remaining - 1, true,
    s.crossed || (decide (i < cutoff) != decide (j < cutoff))⟩,
    if positive s.partners i = positive s.partners j then 0 else 1,
    if s.used then 0 else 1⟩

def successors (cutoff : Nat) (s : State) : List Step :=
  if s.remaining = 0 ∨ s.partners.size ≤ 2 then []
  else
    (if partner s.partners (top s) = top s + 1 then [deleteStep s] else []) ++
      (List.range (top s)).map (swapStep cutoff s)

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

def terminal (s : State) : Nat :=
  if s.remaining = 0 ∧ s.crossed = true ∧
      (List.range s.partners.size).all (fun i ↦ decide (partner s.partners i = standard i)) = true
  then 1 else 0

def validState (stride : Nat) (s : State) : Bool :=
  decide (2 ≤ s.partners.size ∧ s.partners.size % 2 = 0 ∧ s.remaining < stride) &&
    (List.range s.partners.size).all (fun i ↦
      let j := partner s.partners i
      decide (j < s.partners.size ∧ j ≠ i ∧ partner s.partners j = i))

def shifted (stride flip hive value : Nat) : Nat := value <<< (64 * (flip + stride * hive))

def checkRow (stride : Nat) (d : Datum) (ts : List Step) (children : List Datum) : Bool :=
  let steps := completedSteps d.state ts
  validState stride d.state &&
    (steps.map Step.state == children.map Datum.state) &&
    decide (d.count = terminal d.state + (children.map Datum.count).sum ∧ d.count < 2^64) &&
    decide (d.packed = terminal d.state + ((steps.zip children).map
      (fun (step, child) ↦ shifted stride step.flip step.hive child.packed)).sum)

end Hurwitz.DagCore
