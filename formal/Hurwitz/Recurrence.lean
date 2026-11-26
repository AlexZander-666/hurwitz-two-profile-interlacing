import Mathlib

/-!
# Exact Corollary 4.16 coefficient certificate

Coulter–Do, arXiv:2506.04002v1, Corollary 4.16. The state uses twice the genus and
keeps the parts in indexed order. The computed row is `F = (∏ μᵢ) H`.
Proposition 4.18's independent matching enumeration is a separate calculation.
-/

namespace Hurwitz.Recurrence

/-- The genus is stored as twice its value. -/
structure State where
  h : ℕ
  parts : List ℕ
  deriving DecidableEq, Repr

inductive Weight where
  | unit
  | join (partner : ℕ)
  | flip (firstMinusOne : ℕ)
  | shorten
  deriving Repr

structure Term where
  weight : Weight
  rawFactor : ℕ
  factors : List State
  deriving Repr

/-- Ordered bipartitions of the positions retain multiplicities of equal value parts. -/
def splits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | a :: tail => (splits tail).flatMap fun (l, r) ↦ [(a :: l, r), (l, a :: r)]

/-- Multiplication of Corollary 4.16 by the product of the tail parts leaves a
    partner size on joins. Both cut factors cancel. The twist factor is `b(a-1)`. -/
def formula (s : State) : List Term :=
  if s = ⟨0, [1]⟩ then [⟨.unit, 1, []⟩] else
  match s.parts with
  | [] => []
  | a :: tail =>
    let joins := tail.zipIdx.map fun (c, i) ↦
      ⟨.join c, a + c, [⟨s.h, (a + c) :: tail.eraseIdx i⟩]⟩
    let cuts := (List.range (a - 1)).flatMap fun j ↦
      let p := j + 1
      let q := a - p
      let connected := if 2 ≤ s.h then
        [⟨Weight.unit, p * q, [⟨s.h - 2, p :: q :: tail⟩]⟩] else []
      let separate := (splits tail).flatMap fun (l, r) ↦
        (List.range (s.h + 1)).map fun k ↦ ⟨.unit, p * q, [⟨k, p :: l⟩, ⟨s.h - k, q :: r⟩]⟩
      connected ++ separate
    let flips := if 1 < a ∧ 1 ≤ s.h then
      [⟨Weight.flip (a - 1), a * (a - 1), [⟨s.h - 1, s.parts⟩]⟩] else []
    let shortening := if 1 < a then
      [⟨Weight.shorten, a - 1, [⟨s.h, (a - 1) :: tail⟩]⟩] else []
    joins ++ cuts ++ flips ++ shortening

def Weight.eval {R : Type*} [Ring R] (b t : R) : Weight → R
  | .unit => 1
  | .join c => (b + 1) * (c : R)
  | .flip c => b * (c : R)
  | .shorten => t - 1

def Weight.scale : Weight → ℕ
  | .join c | .flip c => c
  | .unit | .shorten => 1

def Weight.parameter {R : Type*} [Ring R] (b t : R) : Weight → R
  | .unit => 1
  | .join _ => b + 1
  | .flip _ => b
  | .shorten => t - 1

private theorem Weight.eval_scale {R : Type*} [CommRing R] (b t : R) (w : Weight) :
    w.eval b t = (w.scale : R) * w.parameter b t := by
  cases w <;> simp [Weight.eval, Weight.scale, Weight.parameter, mul_comm]

def evalFormula {R : Type*} [Ring R] (b t : R) (row : State → R) (s : State) : R :=
  ((formula s).map fun a ↦ a.weight.eval b t * (a.factors.map row).prod).sum

def valid (s : State) : Bool := !s.parts.isEmpty && s.parts.all (fun a ↦ 0 < a)

/-- The normalized recurrence as a hypothesis on a family of genuine rows. -/
def Satisfies416 {R : Type*} [Ring R] (b t : R) (row : State → R) : Prop :=
  ∀ s, valid s = true → row s = evalFormula b t row s

/-- The unnormalized published right-hand side for `H`, with its positive integer factors. -/
def evalPublished416 {R : Type*} [Ring R] (b t : R) (row : State → R) (s : State) : R :=
  ((formula s).map fun a ↦ (a.rawFactor : R) * a.weight.parameter b t * (a.factors.map row).prod).sum

/-- Corollary 4.16 as published, using the base equation `1 · H₀(1) = 1`
    and omitting every negative-genus summand. -/
def SatisfiesPublished416 {R : Type*} [Ring R] (b t : R) (row : State → R) : Prop :=
  ∀ s, valid s = true → (s.parts.headD 0 : R) * row s = evalPublished416 b t row s

def normalized {R : Type*} [Ring R] (row : State → R) (s : State) : R :=
  (s.parts.prod : R) * row s

section Coefficients

private def addLists {A : Type*} (add : A → A → A) : List A → List A → List A
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add a b :: addLists add p q

private def mulLists {A : Type*} (zero : A) (add mul : A → A → A) : List A → List A → List A
  | [], _ => []
  | a :: p, q => addLists add (q.map (mul a)) (zero :: mulLists zero add mul p q)

private def evalList {A R : Type*} [Ring R] (v : R) (f : A → R) : List A → R
  | [] => 0
  | a :: as => f a + v * evalList v f as

private theorem evalList_add {A R : Type*} [Ring R] (v : R) (f : A → R)
    (add : A → A → A) (hf : ∀ a b, f (add a b) = f a + f b) (p q : List A) :
    evalList v f (addLists add p q) = evalList v f p + evalList v f q := by
  induction p generalizing q with
  | nil => rw [addLists, evalList, zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [addLists, evalList, add_zero]
    | cons b q =>
      simp only [addLists, evalList, hf, ih, mul_add]
      abel

private theorem evalList_map_left {A R : Type*} [CommRing R] (v : R) (f : A → R)
    (mul : A → A → A) (hf : ∀ a b, f (mul a b) = f a * f b) (a : A) (q : List A) :
    evalList v f (q.map (mul a)) = f a * evalList v f q := by
  induction q with
  | nil => simp [evalList]
  | cons b q ih =>
    simp only [List.map_cons, evalList, hf, ih]
    ring

private theorem evalList_mul {A R : Type*} [CommRing R] (v : R) (f : A → R)
    (zero : A) (add mul : A → A → A) (hz : f zero = 0)
    (ha : ∀ a b, f (add a b) = f a + f b) (hm : ∀ a b, f (mul a b) = f a * f b)
    (p q : List A) :
    evalList v f (mulLists zero add mul p q) = evalList v f p * evalList v f q := by
  induction p with
  | nil => simp [evalList, mulLists]
  | cons a p ih =>
    rw [mulLists, evalList_add v f add ha, evalList_map_left v f mul hm]
    simp only [evalList, hz, zero_add, ih]
    ring

/-- A dense integer coefficient table indexed by t degree, then by b degree. -/
abbrev Coeffs := List (List ℤ)

private def add : Coeffs → Coeffs → Coeffs := addLists (addLists Int.add)

private def mul : Coeffs → Coeffs → Coeffs :=
  mulLists [] (addLists Int.add) (mulLists 0 Int.add Int.mul)

private def one : Coeffs := [[1]]

/-- Interpret a coefficient table in any commutative ring at `(b,t)`. -/
def evalCoeffs {R : Type*} [CommRing R] (b t : R) : Coeffs → R :=
  evalList t (evalList b fun n : ℤ ↦ (n : R))

def evalB {R : Type*} [Ring R] (b : R) : List ℤ → R :=
  evalList b fun n : ℤ ↦ (n : R)

@[simp] theorem evalB_nil {R : Type*} [Ring R] (b : R) : evalB b [] = 0 := rfl

@[simp] theorem evalB_cons {R : Type*} [Ring R] (b : R) (a : ℤ) (p : List ℤ) :
    evalB b (a :: p) = (a : R) + b * evalB b p := rfl

@[simp] theorem evalCoeffs_nil {R : Type*} [CommRing R] (b t : R) :
    evalCoeffs b t [] = 0 := rfl

@[simp] theorem evalCoeffs_cons {R : Type*} [CommRing R] (b t : R) (a : List ℤ) (p : Coeffs) :
    evalCoeffs b t (a :: p) = evalB b a + t * evalCoeffs b t p := rfl

private theorem eval_add {R : Type*} [CommRing R] (b t : R) (p q : Coeffs) :
    evalCoeffs b t (add p q) = evalCoeffs b t p + evalCoeffs b t q := by
  apply evalList_add
  apply evalList_add
  exact Int.cast_add

private theorem eval_mul {R : Type*} [CommRing R] (b t : R) (p q : Coeffs) :
    evalCoeffs b t (mul p q) = evalCoeffs b t p * evalCoeffs b t q := by
  refine evalList_mul t (evalList b fun n : ℤ ↦ (n : R)) [] _ _ rfl ?_ ?_ p q
  · apply evalList_add
    exact Int.cast_add
  · apply evalList_mul _ _ _ _ _ (Int.cast_zero : ((0 : ℤ) : R) = 0)
    · exact Int.cast_add
    · exact Int.cast_mul

private def Weight.coeffs : Weight → Coeffs
  | .unit => one
  | .join c => [[c, c]]
  | .flip c => [[0, c]]
  | .shorten => [[-1], [1]]

private theorem eval_weight {R : Type*} [CommRing R] (b t : R) (w : Weight) :
    evalCoeffs b t w.coeffs = w.eval b t := by
  cases w <;> simp [Weight.coeffs, Weight.eval, one, evalCoeffs, evalList] <;> ring

private def evalProduct (row : State → Coeffs) (ss : List State) : Coeffs :=
  ss.foldr (fun s acc ↦ mul (row s) acc) one

private def coeffStep (row : State → Coeffs) (s : State) : Coeffs :=
  (formula s).foldr (fun term acc ↦ add (mul term.weight.coeffs (evalProduct row term.factors)) acc) []

private theorem eval_product {R : Type*} [CommRing R] (b t : R) (lookup : State → Coeffs)
    (row : State → R) (ss : List State)
    (h : ∀ s ∈ ss, evalCoeffs b t (lookup s) = row s) :
    evalCoeffs b t (evalProduct lookup ss) = (ss.map row).prod := by
  induction ss with
  | nil => simp [evalProduct, one, evalCoeffs, evalList]
  | cons s ss ih =>
    simp only [evalProduct, List.foldr_cons, eval_mul, List.map_cons, List.prod_cons]
    exact congrArg₂ (· * ·) (h s (List.mem_cons_self ..))
      (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

private theorem eval_step {R : Type*} [CommRing R] (b t : R) (lookup : State → Coeffs)
    (row : State → R) (s : State)
    (h : ∀ term ∈ formula s, ∀ q ∈ term.factors, evalCoeffs b t (lookup q) = row q) :
    evalCoeffs b t (coeffStep lookup s) = evalFormula b t row s := by
  unfold coeffStep evalFormula
  generalize formula s = terms at h ⊢
  induction terms with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, eval_add, eval_mul, eval_weight]
    rw [eval_product b t lookup row a.factors (h a (List.mem_cons_self ..))]
    rw [ih (fun term ht ↦ h term (List.mem_cons_of_mem _ ht))]

private def trim {A : Type*} (isZero : A → Bool) : List A → List A
  | [] => []
  | a :: as => match trim isZero as with
    | [] => if isZero a then [] else [a]
    | b :: bs => a :: b :: bs

private def canonical (p : Coeffs) : Coeffs :=
  trim List.isEmpty (p.map (trim (· == 0)))

private theorem eval_trim {A R : Type*} [Ring R] (v : R) (f : A → R) (isZero : A → Bool)
    (hz : ∀ a, isZero a = true → f a = 0) (p : List A) :
    evalList v f (trim isZero p) = evalList v f p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    unfold trim
    split
    · rename_i h
      have hh : evalList v f p = 0 := ih.symm.trans (congrArg (evalList v f) h)
      by_cases ha : isZero a = true
      · simp [ha, evalList, hh, hz a ha]
      · simp [ha, evalList, hh]
    · rename_i b bs he
      have hh : f b + v * evalList v f bs = evalList v f p :=
        (congrArg (evalList v f) he).symm.trans ih
      simp only [evalList, hh]

private theorem eval_canonical {R : Type*} [CommRing R] (b t : R) (p : Coeffs) :
    evalCoeffs b t (canonical p) = evalCoeffs b t p := by
  unfold canonical evalCoeffs
  rw [eval_trim _ _ _ (fun a h ↦ by
    cases a <;> simp_all [evalList])]
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.map_cons, evalList, ih]
    rw [eval_trim _ _ _ (fun n h ↦ by
      have he : n = 0 := of_decide_eq_true h
      simp [he])]

end Coefficients

section Schedule

private abbrev Ledger := List (State × Coeffs)

private def lookup (s : State) : Ledger → Coeffs
  | [] => []
  | (q, p) :: rest => if q = s then p else lookup s rest

private def canAppend (seen : List State) (s : State) : Bool :=
  valid s && (formula s).all (fun term ↦ term.factors.all (fun q ↦ decide (q ∈ seen)))

private def scheduleOK (seen : List State) : List State → Bool
  | [] => true
  | s :: todo => canAppend seen s && scheduleOK (s :: seen) todo

private def solveFrom (acc : Ledger) : List State → Ledger
  | [] => acc
  | s :: todo => solveFrom ((s, canonical (coeffStep (fun q ↦ lookup q acc) s)) :: acc) todo

private theorem eval_lookup {R : Type*} [CommRing R] (b t : R) (row : State → R)
    (acc : Ledger) (hprev : ∀ p ∈ acc, evalCoeffs b t p.2 = row p.1)
    {s : State} (hs : s ∈ acc.map Prod.fst) :
    evalCoeffs b t (lookup s acc) = row s := by
  induction acc with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨q, data⟩ := p
    by_cases hq : q = s
    · subst q
      simpa [lookup] using hprev (s, data) (List.mem_cons_self ..)
    · simp only [lookup, if_neg hq]
      apply ih (fun p hp ↦ hprev p (List.mem_cons_of_mem _ hp))
      simpa only [List.map_cons, List.mem_cons, Ne.symm hq, false_or] using hs

private theorem solve_sound {R : Type*} [CommRing R] (b t : R) (row : State → R)
    (todo : List State) (acc : Ledger)
    (hf : ∀ s ∈ todo, valid s = true → row s = evalFormula b t row s)
    (hprev : ∀ p ∈ acc, evalCoeffs b t p.2 = row p.1)
    (hs : scheduleOK (acc.map Prod.fst) todo = true) :
    ∀ p ∈ solveFrom acc todo, evalCoeffs b t p.2 = row p.1 := by
  induction todo generalizing acc with
  | nil => exact hprev
  | cons s todo ih =>
    simp only [scheduleOK, Bool.and_eq_true, canAppend] at hs
    rcases hs with ⟨⟨hv, hdep⟩, hs⟩
    have hq : ∀ term ∈ formula s, ∀ q ∈ term.factors,
        evalCoeffs b t (lookup q acc) = row q := by
      intro term ht q hmem
      apply eval_lookup b t row acc hprev
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdep term ht) q hmem)
    have he := (eval_step b t (fun q ↦ lookup q acc) row s hq).trans
      (hf s (List.mem_cons_self ..) hv).symm
    let data := canonical (coeffStep (fun q ↦ lookup q acc) s)
    change ∀ p ∈ solveFrom ((s, data) :: acc) todo, evalCoeffs b t p.2 = row p.1
    apply ih ((s, data) :: acc) (fun q hq ↦ hf q (List.mem_cons_of_mem _ hq)) ?_ hs
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (eval_canonical b t _).trans he
    · exact hprev p hp

private theorem solve_states (todo : List State) (acc : Ledger) :
    (solveFrom acc todo).map Prod.fst = todo.reverse ++ acc.map Prod.fst := by
  induction todo generalizing acc with
  | nil => rfl
  | cons s todo ih =>
    rw [solveFrom, ih, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

private def visit (fuel : ℕ) (s : State) (seen : List State) : List State :=
  match fuel with
  | 0 => seen
  | k + 1 =>
    if s ∈ seen then seen else
      s :: ((formula s).flatMap Term.factors).foldl (fun acc q ↦ visit k q acc) seen

def state32 : State := ⟨4, [3, 2]⟩

def state42 : State := ⟨4, [4, 2]⟩

private def controlStates : List State := [⟨0, [4]⟩, ⟨0, [2, 2]⟩, ⟨0, [1, 1, 1]⟩]

private def schedule : List State :=
  ((state32 :: state42 :: controlStates).foldl (fun prior s ↦ visit 12 s prior) []).reverse

set_option maxRecDepth 4096 in
private theorem schedule_checked : scheduleOK [] schedule = true := by decide +kernel

private def solution : Ledger := solveFrom [] schedule

private theorem row_at_state {R : Type*} [CommRing R] (b t : R) (row : State → R)
    (hf : ∀ q ∈ schedule, valid q = true → row q = evalFormula b t row q)
    {s : State} (hs : s ∈ schedule) :
    evalCoeffs b t (lookup s solution) = row s := by
  apply eval_lookup b t row solution (solve_sound b t row schedule [] hf (by simp) schedule_checked)
  rw [solution, solve_states]
  simpa using hs

/-- The raw `F₄(3,2)` coefficients, by ascending powers of `t`, then of `b`. -/
def raw32 : Coeffs :=
  [[], [3402, 10206, 26538, 36066, 23982, 7650],
    [15450, 46350, 120948, 164646, 109764, 35166],
    [15450, 46350, 120948, 164646, 109764, 35166],
    [3402, 10206, 26538, 36066, 23982, 7650]]

/-- The raw `F₄(4,2)` coefficients, by ascending powers of `t`, then of `b`. -/
def raw42 : Coeffs :=
  [[], [16296, 48888, 132612, 183744, 124860, 41136],
    [114256, 342768, 935608, 1299936, 887344, 294504],
    [205376, 616128, 1684776, 2342672, 1601096, 532448],
    [114256, 342768, 935608, 1299936, 887344, 294504],
    [16296, 48888, 132612, 183744, 124860, 41136]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem checked_rows : lookup state32 solution = raw32 ∧ lookup state42 solution = raw42 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checked_members : state32 ∈ schedule ∧ state42 ∈ schedule := by decide +kernel

private theorem rows_of_schedule {R : Type*} [CommRing R] (b t : R) (row : State → R)
    (h : ∀ q ∈ schedule, valid q = true → row q = evalFormula b t row q) :
    row state32 = evalCoeffs b t raw32 ∧ row state42 = evalCoeffs b t raw42 := by
  constructor
  · rw [← checked_rows.1]
    exact (row_at_state b t row h checked_members.1).symm
  · rw [← checked_rows.2]
    exact (row_at_state b t row h checked_members.2).symm

/-- For any row family satisfying the normalized recurrence, the two
    specified rows equal these integer coefficient tables, at all specializations. -/
theorem rows_of_recurrence {R : Type*} [CommRing R] (b t : R) (row : State → R)
    (h : Satisfies416 b t row) :
    row state32 = evalCoeffs b t raw32 ∧ row state42 = evalCoeffs b t raw42 :=
  rows_of_schedule b t row (fun s _ ↦ h s)

private def balance (s : State) (a : Term) : Prop :=
  s.parts.tail.prod * a.rawFactor = a.weight.scale * (a.factors.map (·.parts.prod)).prod

private instance (s : State) (a : Term) : Decidable (balance s a) :=
  inferInstanceAs (Decidable (_ = _))

set_option maxRecDepth 4096 in
private theorem checked_balances :
    schedule.all (fun s ↦ (formula s).all (fun a ↦ decide (balance s a))) = true := by
  decide +kernel

private theorem product_normalized {R : Type*} [CommRing R] (H : State → R) (ls : List State) :
    (ls.map (normalized H)).prod = (((ls.map (·.parts.prod)).prod : ℕ) : R) *
      (ls.map H).prod := by
  induction ls with
  | nil => simp
  | cons q ls ih =>
    simp only [List.map_cons, List.prod_cons, normalized, ih, Nat.cast_mul]
    ring

private theorem normalize_on_schedule {R : Type*} [CommRing R] (b t : R) (H : State → R)
    (h : SatisfiesPublished416 b t H) (s : State) (hm : s ∈ schedule) (hv : valid s = true) :
    normalized H s = evalFormula b t (normalized H) s := by
  have hp : s.parts.prod = s.parts.tail.prod * s.parts.headD 0 := by
    cases hs : s.parts with
    | nil => simp [valid, hs] at hv
    | cons a as => simp [Nat.mul_comm]
  have heq (a : Term) (ha : a ∈ formula s) :
      (s.parts.tail.prod : R) * ((a.rawFactor : R) * a.weight.parameter b t *
          (a.factors.map H).prod) =
        a.weight.eval b t * (a.factors.map (normalized H)).prod := by
    have he : balance s a := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp checked_balances s hm) a ha)
    have he' := congrArg (fun n : ℕ ↦ (n : R)) he
    simp only [Nat.cast_mul] at he'
    rw [Weight.eval_scale, product_normalized]
    calc
      _ = ((s.parts.tail.prod : R) * (a.rawFactor : R)) *
          (a.weight.parameter b t * (a.factors.map H).prod) := by ring
      _ = _ := by rw [he']; ring
  calc
    normalized H s = (s.parts.tail.prod : R) * ((s.parts.headD 0 : R) * H s) := by
      rw [normalized, hp, Nat.cast_mul, mul_assoc]
    _ = (s.parts.tail.prod : R) * evalPublished416 b t H s := by rw [h s hv]
    _ = evalFormula b t (normalized H) s := by
      unfold evalPublished416 evalFormula
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left heq)

/-- Corollary 4.16 in the paper's unnormalized form yields both raw rows. This
    uses the termwise scale check on all states visited by the finite calculation. -/
theorem rows_of_published_recurrence {R : Type*} [CommRing R] (b t : R) (H : State → R)
    (h : SatisfiesPublished416 b t H) :
    6 * H state32 = evalCoeffs b t raw32 ∧ 8 * H state42 = evalCoeffs b t raw42 := by
  have hrows := rows_of_schedule b t (normalized H) (normalize_on_schedule b t H h)
  simpa [normalized, state32, state42] using hrows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem checked_controls :
    lookup ⟨0, [4]⟩ solution = [[], [1], [3], [1]] ∧
    lookup ⟨0, [2, 2]⟩ solution = [[], [4, 4], [10, 10], [4, 4]] ∧
    lookup ⟨0, [1, 1, 1]⟩ solution = [[], [4, 8, 4], [4, 8, 4]] := by decide +kernel

end Schedule

#print axioms schedule_checked
#print axioms checked_rows
#print axioms checked_controls
#print axioms rows_of_recurrence
#print axioms checked_balances
#print axioms rows_of_published_recurrence

end Hurwitz.Recurrence
