import Hurwitz.MatchingWords
import Hurwitz.Charge

/-! Local verification of the compressed path DAG. Its identification with
the full monotone word sum is a separate obligation. -/

namespace Hurwitz.Dag

structure State where
  partners : Array Nat
  remaining : Nat
  used : Bool
  crossed : Bool
  deriving DecidableEq, Inhabited

structure Step where
  label : Nat
  state : State
  flip : Nat
  hive : Nat
  deriving DecidableEq

/-- Label `0` denotes deletion. A swap at smaller endpoint `i` uses label `i+1`. -/
structure Link where
  label : Nat
  child : Nat
  flip : Nat
  hive : Nat
  deriving Inhabited

structure Row where
  state : State
  count : Nat
  packed : Nat
  links : Array Link
  deriving Inhabited

def partner (p : Array Nat) (i : Nat) : Nat := p[i]?.getD 0

def standard (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1

def validState (stride : Nat) (s : State) : Bool :=
  decide (2 ≤ s.partners.size ∧ s.partners.size % 2 = 0 ∧ s.remaining < stride) &&
    (List.range s.partners.size).all (fun i ↦
      let j := partner s.partners i
      decide (j < s.partners.size ∧ j ≠ i ∧ partner s.partners j = i))

def terminal (s : State) : Nat :=
  if s.remaining = 0 ∧ s.crossed = true ∧
      (List.range s.partners.size).all (fun i ↦ decide (partner s.partners i = standard i)) = true
  then 1 else 0

theorem terminal_eq_one_iff (s : State) : terminal s = 1 ↔
    s.remaining = 0 ∧ s.crossed = true ∧
      ∀ i < s.partners.size, partner s.partners i = standard i := by
  unfold terminal
  split <;> simp_all [List.all_eq_true, List.mem_range]

/-- If the remaining word uses lower high endpoints, the last pair can agree
    with the final standard pair only if it already agrees before that word. -/
theorem pair_iff_of_lower_suffix {n : Nat} (m : Equiv.Perm (Fin n))
    (xs : List (Fin n × Fin n)) (high last : Fin n) (hl : high < last)
    (h : ∀ a ∈ xs, a.1 < a.2 ∧ a.2 < high) :
    Hurwitz.MatchingWords.execute m xs high = last ↔ m high = last := by
  apply Hurwitz.MatchingWords.execute_pair_iff_of_avoids
  intro a ha
  obtain ⟨hab, hb⟩ := h a ha
  exact ⟨(hab.trans hb).ne', hb.ne', (hab.trans (hb.trans hl)).ne', (hb.trans hl).ne'⟩

def top (s : State) : Nat := s.partners.size - 2

def peak (p : Array Nat) (i : Nat) : Nat :=
  ((List.range (p.size - 1)).foldl (fun (j, hi) _ ↦
    let k := standard (partner p j)
    (k, max hi k)) (i, i)).2

def positive (p : Array Nat) (i : Nat) : Bool := decide (peak p (standard i) < peak p i)

def swapPartners (p : Array Nat) (i j : Nat) : Array Nat :=
  ((List.range p.size).map (Hurwitz.MatchingWords.updatePartners (partner p) (i, j))).toArray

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

/-- A nonterminal row includes all smaller swap endpoints, even when the
    standard last pair can also be deleted. -/
theorem mem_successors_swap (cutoff : Nat) (s : State) (i : Nat)
    (hr : s.remaining ≠ 0) (hn : 2 < s.partners.size) (hi : i < top s) :
    swapStep cutoff s i ∈ successors cutoff s := by
  simp only [successors, if_neg (not_or.mpr ⟨hr, not_le.mpr hn⟩), List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- The step list is exactly the allowed labelled alternatives. -/
theorem mem_successors_iff (cutoff : Nat) (s : State) (e : Step) :
    e ∈ successors cutoff s ↔ s.remaining ≠ 0 ∧ 2 < s.partners.size ∧
      ((partner s.partners (top s) = top s + 1 ∧ e = deleteStep s) ∨
        ∃ i < top s, e = swapStep cutoff s i) := by
  by_cases hr : s.remaining = 0 <;> by_cases hn : s.partners.size ≤ 2
  all_goals simp [successors, hr, hn, eq_comm] <;> omega

def getRow (rows : Array Row) (i : Nat) : Row := rows[i]?.getD default

def linkOK (rows : Array Row) (index : Nat) (target : Step) (edge : Link) : Bool :=
  decide (edge.child < index ∧ edge.child < rows.size ∧
    target.label = edge.label ∧ target.state = (getRow rows edge.child).state ∧
    target.flip = edge.flip ∧ target.hive = edge.hive)

def countChildren (rows : Array Row) (r : Row) : Nat :=
  terminal r.state + (r.links.toList.map fun e ↦ (getRow rows e.child).count).sum

def shifted (stride flip hive value : Nat) : Nat := value <<< (64 * (flip + stride * hive))

def packedChildren (rows : Array Row) (stride : Nat) (r : Row) : Nat :=
  terminal r.state + (r.links.toList.map fun e ↦
    shifted stride e.flip e.hive (getRow rows e.child).packed).sum

def rowOK (cutoff stride : Nat) (rows : Array Row) (i : Nat) : Bool :=
  let r := getRow rows i
  let targets := successors cutoff r.state
  validState stride r.state && decide (targets.length = r.links.size) &&
    (targets.zip r.links.toList).all (fun (a, b) ↦ linkOK rows i a b) &&
    decide (r.count = countChildren rows r ∧ r.count < 2^64 ∧
      r.packed = packedChildren rows stride r)

def tableOK (cutoff stride : Nat) (rows : Array Row) : Bool :=
  (List.range rows.size).all (rowOK cutoff stride rows)

theorem rowOK_of_tableOK {cutoff stride : Nat} {rows : Array Row}
    (h : tableOK cutoff stride rows = true) {i : Nat} (hi : i < rows.size) :
    rowOK cutoff stride rows i = true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr hi)

/-- Certified rows have the complete recomputed step list, backward references,
    and the exact unweighted and packed arithmetic recurrence. -/
theorem row_equations {cutoff stride : Nat} {rows : Array Row}
    (h : tableOK cutoff stride rows = true) {i : Nat} (hi : i < rows.size) :
    let r := getRow rows i
    validState stride r.state = true ∧
      (successors cutoff r.state).length = r.links.size ∧
      (∀ z ∈ (successors cutoff r.state).zip r.links.toList,
        z.2.child < i ∧ z.2.child < rows.size ∧
        z.1.label = z.2.label ∧ z.1.state = (getRow rows z.2.child).state ∧
        z.1.flip = z.2.flip ∧ z.1.hive = z.2.hive) ∧
      r.count = countChildren rows r ∧ r.count < 2^64 ∧
      r.packed = packedChildren rows stride r := by
  have hrow := rowOK_of_tableOK h hi
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, linkOK] at hrow
  exact ⟨hrow.1.1.1, hrow.1.1.2, hrow.1.2, hrow.2⟩

private theorem zip_at {A B : Type*} {xs : List A} {ys : List B} (i : Nat)
    (hx : i < xs.length) (hy : i < ys.length) : (xs[i], ys[i]) ∈ xs.zip ys := by
  have hit : i < (xs.zip ys).length := by simpa using And.intro hx hy
  exact List.mem_iff_getElem.mpr ⟨i, hit, List.getElem_zip⟩

/-- Any theoretically allowed transition occurs at a checked position in the table. -/
theorem every_step_has_checked_link {cutoff stride : Nat} {rows : Array Row}
    (h : tableOK cutoff stride rows = true) {i : Nat} (hi : i < rows.size)
    (s : Step) (hs : s ∈ successors cutoff (getRow rows i).state) :
    ∃ e ∈ (getRow rows i).links.toList,
      e.child < i ∧ e.child < rows.size ∧ s.label = e.label ∧
      s.state = (getRow rows e.child).state ∧ s.flip = e.flip ∧ s.hive = e.hive := by
  obtain ⟨_, hlen, hlinks, _⟩ := row_equations h hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  have hj' : j < (getRow rows i).links.toList.length := by simpa [← hlen] using hj
  have hz := zip_at j hj hj'
  exact ⟨_, List.mem_iff_getElem.mpr ⟨j, hj', rfl⟩, hlinks _ hz⟩

def countStep (cutoff : Nat) (f : State → Nat) (s : State) : Nat :=
  terminal s + ((successors cutoff s).map fun e ↦ f e.state).sum

def packedStep (cutoff stride : Nat) (f : State → Nat) (s : State) : Nat :=
  terminal s + ((successors cutoff s).map fun e ↦ shifted stride e.flip e.hive (f e.state)).sum

private theorem sum_map_eq_of_zip {A B : Type*} (f : A → Nat) (g : B → Nat)
    (xs : List A) (ys : List B) (hlen : xs.length = ys.length)
    (h : ∀ z ∈ xs.zip ys, f z.1 = g z.2) : (xs.map f).sum = (ys.map g).sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons] at h
      simp only [List.map_cons, List.sum_cons]
      rw [h (x, y) (List.mem_cons_self ..)]
      congr 1
      exact ih ys (Nat.succ.inj hlen) (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))

/-- The checked operations determine the stored values from the abstract compressed
recurrence. This statement requires no closed-form formulas for its terms. -/
theorem values_agree {cutoff stride : Nat} {rows : Array Row}
    (h : tableOK cutoff stride rows = true) (count packed : State → Nat)
    (hc : ∀ s, count s = countStep cutoff count s)
    (hp : ∀ s, packed s = packedStep cutoff stride packed s)
    (i : Nat) (hi : i < rows.size) :
    (getRow rows i).count = count (getRow rows i).state ∧
      (getRow rows i).packed = packed (getRow rows i).state := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    let r := getRow rows i
    let xs := successors cutoff r.state
    let ys := r.links.toList
    obtain ⟨_, hl, hlinks, hct, _, hpt⟩ := row_equations h hi
    have hlen : xs.length = ys.length := by simpa [xs, ys, r] using hl
    constructor
    · change r.count = count r.state
      rw [hc r.state, hct]
      unfold countStep countChildren
      congr 1
      symm
      apply sum_map_eq_of_zip _ _ _ _ hlen
      intro z hz
      obtain ⟨hj, hj', _, hs, _, _⟩ := hlinks z hz
      rw [hs]
      exact (ih _ hj hj').1.symm
    · change r.packed = packed r.state
      rw [hp r.state, hpt]
      unfold packedStep packedChildren
      congr 1
      symm
      apply sum_map_eq_of_zip _ _ _ _ hlen
      intro z hz
      obtain ⟨hj, hj', _, hs, hf, hh⟩ := hlinks z hz
      rw [hs, hf, hh, (ih _ hj hj').2]

#print axioms mem_successors_iff
#print axioms terminal_eq_one_iff
#print axioms pair_iff_of_lower_suffix
#print axioms row_equations
#print axioms every_step_has_checked_link
#print axioms values_agree

end Hurwitz.Dag
