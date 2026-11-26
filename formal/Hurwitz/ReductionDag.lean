import Hurwitz.ReductionPrefix
import Hurwitz.DagCharge
import Hurwitz.DagEval

/-! Identification of compressed checker states with bounded matching executions. -/

namespace Hurwitz.Reduction

open Equiv MatchingWords Paths
open scoped BigOperators

structure Models (st : Dag.State) {n : ℕ} (s m : Perm (Fin n)) : Prop where
  size : st.partners.size = n
  even : n % 2 = 0
  size_ge : 2 ≤ n
  standard : ∀ i, Dag.standard i.val = (s i).val
  partner : ∀ i, Dag.partner st.partners i.val = (m i).val
  involutive : Function.Involutive m
  fixedFree : ∀ i, m i ≠ i

def topVertex (st : Dag.State) {n : ℕ} {s m : Perm (Fin n)}
    (h : Models st s m) : Fin n :=
  ⟨Dag.top st, by rw [Dag.top,h.size]; have := h.size_ge; omega⟩

def highVertex (st : Dag.State) {n : ℕ} {s m : Perm (Fin n)}
    (h : Models st s m) : Fin n :=
  ⟨Dag.top st + 1, by rw [Dag.top,h.size]; have := h.size_ge; omega⟩

theorem topVertex_add_two {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)}
    (h : Models st s m) : (topVertex st h).val + 2 = n := by
  have := h.size_ge
  change st.partners.size - 2 + 2 = n
  rw [h.size]
  omega

theorem topVertex_even {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)}
    (h : Models st s m) : (topVertex st h).val % 2 = 0 := by
  have := topVertex_add_two h
  have := h.even
  omega

theorem standard_top_high {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)}
    (h : Models st s m) :
    s (topVertex st h) = highVertex st h ∧ s (highVertex st h) = topVertex st h := by
  let top := topVertex st h
  let high := highVertex st h
  have hv : high.val = top.val + 1 := rfl
  have he : top.val % 2 = 0 := topVertex_even h
  have ho : high.val % 2 ≠ 0 := by omega
  constructor
  · apply Fin.ext
    rw [← h.standard top]
    change Dag.standard top.val = high.val
    rw [Dag.standard, if_pos he, hv]
  · apply Fin.ext
    rw [← h.standard high]
    change Dag.standard high.val = top.val
    rw [Dag.standard, if_neg ho, hv]
    omega

theorem paired_iff {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)} (h : Models st s m) :
    Dag.partner st.partners (Dag.top st) = Dag.top st + 1 ↔
      m (topVertex st h) = highVertex st h := by
  rw [show Dag.top st = (topVertex st h).val from rfl, h.partner]
  change (m (topVertex st h)).val = (highVertex st h).val ↔ _
  exact Fin.val_inj

private theorem partner_swap (p : Array Nat) (i j v : ℕ) (hv : v < p.size) :
    Dag.partner (Dag.swapPartners p i j) v =
      updatePartners (Dag.partner p) (i,j) v := by
  simp [Dag.partner, Dag.swapPartners, hv]

theorem models_swap {cutoff : ℕ} {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)}
    (h : Models st s m) (i : Fin n) :
    Models (Dag.swapStep cutoff st i.val).state s (rewire m (i,topVertex st h)) := by
  have hp := rewire_preserves_matching m h.involutive h.fixedFree (i,topVertex st h)
  refine ⟨by simp [Dag.swapStep,Dag.swapPartners,h.size],h.even,h.size_ge,h.standard,?_,hp.1,hp.2⟩
  intro v
  let j := topVertex st h
  change Dag.partner (Dag.swapPartners st.partners i.val j.val) v.val = (rewire m (i,j) v).val
  rw [partner_swap _ _ _ _ (h.size.symm ▸ v.isLt),
    rewire_eq_updatePartners m h.involutive h.fixedFree]
  simp only [updatePartners, h.partner i, h.partner j, h.partner v, Fin.val_inj]
  simp only [apply_ite (Fin.val : Fin n → ℕ)]

private theorem partner_extract (p : Array Nat) (k i : ℕ) (hk : k ≤ p.size) (hi : i < k) :
    Dag.partner (p.extract 0 k) i = Dag.partner p i := by
  rw [Dag.partner, Array.getElem?_extract, Nat.min_eq_left hk, Nat.sub_zero, if_pos hi, Nat.zero_add]
  rfl

def restrictTop {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)} (h : Models st s m)
    (a : Perm (Fin n)) (hap : a (topVertex st h) = highVertex st h)
    (har : a (highVertex st h) = topVertex st h) : Perm (Fin (Dag.top st)) :=
  restrictPrefix (show Dag.top st ≤ n by have := topVertex_add_two h; change Dag.top st + 2 = n at this; omega)
    a (prefix_preserved_of_pair (topVertex_add_two h).symm a _ _ rfl rfl hap har)

theorem restrictTop_comm {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)} (h : Models st s m)
    (a : Perm (Fin n)) (hap : a (topVertex st h) = highVertex st h)
    (har : a (highVertex st h) = topVertex st h) (hk : Dag.top st ≤ n) (v : Fin (Dag.top st)) :
    a (v.castLE hk) = (restrictTop h a hap har v).castLE hk :=
  restrictPrefix_comm hk a _ v

theorem models_delete {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)}
    (h : Models st s m) (hw : 2 < n)
    (hp : m (topVertex st h) = highVertex st h)
    (hr : m (highVertex st h) = topVertex st h) :
    Models (Dag.deleteStep st).state
      (restrictTop h s (standard_top_high h).1 (standard_top_high h).2) (restrictTop h m hp hr) := by
  let k := Dag.top st
  have hkn : k + 2 = n := topVertex_add_two h
  have hk : k ≤ n := by omega
  have hkSize : k ≤ st.partners.size := h.size.symm ▸ hk
  have he : k % 2 = 0 := topVertex_even h
  let m₀ := restrictTop h m hp hr
  have hm (v : Fin k) : m (v.castLE hk) = (m₀ v).castLE hk := restrictTop_comm h m hp hr hk v
  refine ⟨?_,he,by omega,?_,?_,?_,?_⟩
  · change (st.partners.extract 0 k).size = k
    simp [Array.size_extract, Nat.min_eq_left hkSize]
  · intro v
    exact (h.standard (v.castLE hk)).trans
      (congrArg Fin.val (restrictTop_comm h s (standard_top_high h).1 (standard_top_high h).2 hk v))
  · intro v
    change Dag.partner (st.partners.extract 0 k) v.val = (m₀ v).val
    rw [partner_extract st.partners k v.val hkSize v.isLt]
    exact (h.partner (v.castLE hk)).trans (congrArg Fin.val (hm v))
  · intro v
    apply (Fin.castLEEmb hk).injective
    change (m₀ (m₀ v)).castLE hk = v.castLE hk
    rw [← hm, ← hm]
    exact h.involutive _
  · intro v hv
    exact h.fixedFree (v.castLE hk) ((hm v).trans (congrArg (Fin.castLE hk) hv))

theorem terminal_model {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)} (h : Models st s m) :
    Dag.terminal st = if st.remaining = 0 ∧ m = s ∧ st.crossed = true then 1 else 0 := by
  have he : (∀ i < st.partners.size, Dag.partner st.partners i = Dag.standard i) ↔ m = s := by
    constructor
    · intro ha
      apply Equiv.ext
      intro i
      apply Fin.ext
      rw [← h.partner, ← h.standard]
      exact ha _ (h.size.symm ▸ i.isLt)
    · intro hm i hi
      let v : Fin n := ⟨i, h.size ▸ hi⟩
      exact (h.partner v).trans (hm ▸ (h.standard v).symm)
  simp only [Dag.terminal, List.all_eq_true, List.mem_range, decide_eq_true_eq, he,
    and_comm, and_assoc]

section Weighted

variable {R : Type*} [CommSemiring R]

def weightedEval (b u : R) (cutoff : ℕ) : Dag.State → R :=
  Dag.evaluate cutoff (fun st ↦ (Dag.terminal st : R))
    (fun e x ↦ b ^ e.flip * u ^ e.hive * x)

theorem weightedEval_step (b u : R) (cutoff : ℕ) (st : Dag.State) :
    weightedEval b u cutoff st = (Dag.terminal st : R) +
      ((Dag.successors cutoff st).map fun e ↦ b ^ e.flip * u ^ e.hive *
        weightedEval b u cutoff e.state).sum :=
  Dag.evaluate_step _ _ _ _

private theorem sum_range_list (f : ℕ → R) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i : Fin k, f i.val := by
  have eq' : ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [eq', Fin.sum_univ_eq_sum_range]

private theorem swap_weight (b u : R) (cutoff : ℕ) {st : Dag.State} {n : ℕ} {s m : Perm (Fin n)}
    (h : Models st s m) (i : Fin n) :
    b ^ (Dag.swapStep cutoff st i.val).flip * u ^ (Dag.swapStep cutoff st i.val).hive =
      stepWeight b u s m (lastAt (topVertex st h) st.used) (i,topVertex st h) := by
  rw [Dag.swapStep_flip_eq_charge st h.size s m h.standard h.partner i (topVertex st h) rfl,
    stepWeight_top b u s m (topVertex st h) st.used _ rfl]
  cases hu : st.used <;> simp [Dag.swapStep, hu]

/-- The compressed DAG evaluates the same bivariate weighted sum as the
 bounded word recurrence on every represented state. -/
theorem boundedDP_eq_weightedEval (b u : R) (cutoff : ℕ) {st : Dag.State}
    {n : ℕ} {s m : Perm (Fin n)} (h : Models st s m) :
    boundedDP b u s cutoff n st.remaining m (lastAt (topVertex st h) st.used) st.crossed =
      weightedEval b u cutoff st := by
  rw [weightedEval_step,terminal_model h]
  by_cases hz : st.remaining = 0
  · simp [hz, Dag.successors, boundedDP, apply_ite (Nat.cast : ℕ → R)]
  have hzero : ((if st.remaining = 0 ∧ m = s ∧ st.crossed = true then 1 else 0 : ℕ) : R) = 0 := by
    simp [hz]
  rw [hzero,zero_add]
  by_cases hn : n ≤ 2
  · have hsize : st.partners.size ≤ 2 := h.size.symm ▸ hn
    cases hr : st.remaining with
    | zero => exact (hz hr).elim
    | succ r =>
      rw [boundedDP_succ_of_small b u s m cutoff n r hn]
      simp [Dag.successors, hsize]
  have hn' : 2 < n := Nat.lt_of_not_ge hn
  have hsize : 2 < st.partners.size := h.size.symm ▸ hn'
  obtain ⟨r,hr⟩ : ∃ r, st.remaining = r+1 := ⟨st.remaining-1, by omega⟩
  let top := topVertex st h
  let high := highVertex st h
  let k := Dag.top st
  have htv : top.val = k := rfl
  have hk : k + 2 = n := topVertex_add_two h
  have hk' : k ≤ n := by omega
  have hcut := boundedDP_split_paired b u s m cutoff r top high (topVertex_even h) rfl
    (standard_top_high h).1 st.used st.crossed
  change boundedDP b u s cutoff (k+2) (r+1) m (lastAt top st.used) st.crossed = _ at hcut
  rw [hk] at hcut
  change boundedDP b u s cutoff n st.remaining m (lastAt top st.used) st.crossed = _
  rw [← hr] at hcut
  rw [hcut, Dag.successors, if_neg (not_or.mpr ⟨hz,not_le.mpr hsize⟩),
    List.map_append, List.sum_append, List.map_map]
  have hswap :
      (∑ a ∈ topSteps top, stepWeight b u s m (lastAt top st.used) a *
        boundedDP b u s cutoff (top.val+2) r (rewire m a) (some a.2) (st.crossed || crossing cutoff a)) =
      ((List.range k).map (fun i ↦ b ^ (Dag.swapStep cutoff st i).flip *
        u ^ (Dag.swapStep cutoff st i).hive * weightedEval b u cutoff (Dag.swapStep cutoff st i).state)).sum := by
    rw [topSteps_eq_map, Finset.sum_map, sum_range_list]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let i : Fin n := j.castLE top.isLt.le
    let e := Dag.swapStep cutoff st i.val
    have he : e ∈ Dag.successors cutoff st :=
      Dag.mem_successors_swap cutoff st i.val hz hsize j.isLt
    have hm := models_swap (cutoff := cutoff) h i
    have hrec := boundedDP_eq_weightedEval b u cutoff hm
    have hir : e.state.remaining = r := by
      change st.remaining - 1 = r
      omega
    have hil : lastAt (topVertex e.state hm) e.state.used = some top := by
      change some (topVertex e.state hm) = some top
      congr 1
      apply Fin.ext
      change e.state.partners.size - 2 = st.partners.size - 2
      rw [hm.size,h.size]
    have hic : e.state.crossed = (st.crossed || crossing cutoff (i,top)) := rfl
    change stepWeight b u s m (lastAt top st.used) (i,top) *
        boundedDP b u s cutoff (k+2) r (rewire m (i,top)) (some top)
          (st.crossed || crossing cutoff (i,top)) =
      b ^ e.flip * u ^ e.hive * weightedEval b u cutoff e.state
    rw [hk, ← swap_weight b u cutoff h i, ← hrec, hir, hil, hic]
  rw [hswap,add_comm]
  by_cases hp : m top = high
  · have hpr : Dag.partner st.partners (Dag.top st) = Dag.top st + 1 := (paired_iff h).mpr hp
    have hrev : m high = top := by simpa only [hp] using h.involutive top
    let sm := restrictTop h s (standard_top_high h).1 (standard_top_high h).2
    let mm := restrictTop h m hp hrev
    let e := Dag.deleteStep st
    have he : e ∈ Dag.successors cutoff st :=
      (Dag.mem_successors_iff cutoff st e).mpr ⟨hz,hsize,Or.inl ⟨hpr,rfl⟩⟩
    have hm : Models e.state sm mm := models_delete h hn' hp hrev
    have hs := restrictTop_comm h s (standard_top_high h).1 (standard_top_high h).2 hk'
    have hcomm := restrictTop_comm h m hp hrev hk'
    have hout := above_prefix_agree_of_pair hk.symm s m top high rfl rfl
      (standard_top_high h).1 (standard_top_high h).2 hp hrev
    have hprefix := boundedDP_prefix b u hk' cutoff k st.remaining le_rfl
      s m sm mm hs hcomm hout none st.crossed
    have hrec := boundedDP_eq_weightedEval b u cutoff hm
    change boundedDP b u sm cutoff k st.remaining mm none st.crossed = weightedEval b u cutoff e.state at hrec
    change boundedDP b u s cutoff k st.remaining m none st.crossed =
      boundedDP b u sm cutoff k st.remaining mm none st.crossed at hprefix
    rw [htv, if_pos hp, if_pos hpr, hprefix, hrec]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Dag.deleteStep, pow_zero, one_mul, k, e]
    rfl
  · have hpr : Dag.partner st.partners (Dag.top st) ≠ Dag.top st + 1 := fun hh ↦ hp ((paired_iff h).mp hh)
    simp only [hp,hpr,if_false,List.map_nil,List.sum_nil,zero_add,k]
    rfl
termination_by Dag.rank st
decreasing_by
  all_goals exact Dag.successor_rank_lt he

end Weighted

theorem weightedEval_one (cutoff : ℕ) (st : Dag.State) :
    weightedEval (1 : ℕ) 1 cutoff st = Dag.pathCount cutoff st := by
  have hw : (fun (e : Dag.Step) (x : ℕ) ↦ 1 ^ e.flip * 1 ^ e.hive * x) = (fun _ x ↦ x) := by
    funext e x
    simp
  exact congrArg (fun w ↦ Dag.evaluate cutoff Dag.terminal w st) hw

theorem weightedEval_packed (cutoff stride : ℕ) (st : Dag.State) :
    weightedEval (2^64 : ℕ) ((2^64)^stride) cutoff st = Dag.pathPacked cutoff stride st := by
  have hw : (fun (e : Dag.Step) (x : ℕ) ↦ (2^64)^e.flip * ((2^64)^stride)^e.hive * x) =
      (fun e x ↦ Dag.shifted stride e.flip e.hive x) := by
    funext e x
    rw [Dag.shifted, Nat.shiftLeft_eq, ← pow_mul (2^64 : ℕ), ← pow_add, ← pow_mul, mul_comm x]
  exact congrArg (fun w ↦ Dag.evaluate cutoff Dag.terminal w st) hw

open Connectivity WordWeights

def root32 : Dag.State := ⟨#[5,2,1,4,3,0,9,8,7,6],9,false,false⟩

def root42 : Dag.State := ⟨#[7,2,1,4,3,6,5,0,11,10,9,8],10,false,false⟩

theorem models_root32 : Models root32 std5 mat5 := by
  refine ⟨rfl,by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · change ∀ i : Fin 10, mat5 (mat5 i) = i
    decide +kernel
  · decide +kernel

theorem models_root42 : Models root42 std6 mat6 := by
  refine ⟨rfl,by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · change ∀ i : Fin 12, mat6 (mat6 i) = i
    decide +kernel
  · decide +kernel

theorem paper32_eq_weightedEval {R : Type*} [CommSemiring R] (b u : R) :
    paperSum b u 10 std5 mat5 9 = weightedEval b u 6 root32 := by
  rw [Paths.raw32_eq_dp, ← boundedDP_eq_dp_of_le b u std5 6 10 9 le_rfl]
  exact boundedDP_eq_weightedEval b u 6 models_root32

theorem paper42_eq_weightedEval {R : Type*} [CommSemiring R] (b u : R) :
    paperSum b u 12 std6 mat6 10 = weightedEval b u 8 root42 := by
  rw [Paths.raw42_eq_dp, ← boundedDP_eq_dp_of_le b u std6 8 12 10 le_rfl]
  exact boundedDP_eq_weightedEval b u 8 models_root42

theorem paper32_eq_count : paperSum (1 : ℕ) 1 10 std5 mat5 9 = Dag.pathCount 6 root32 := by
  rw [paper32_eq_weightedEval, weightedEval_one]

theorem paper42_eq_count : paperSum (1 : ℕ) 1 12 std6 mat6 10 = Dag.pathCount 8 root42 := by
  rw [paper42_eq_weightedEval, weightedEval_one]

theorem paper32_eq_packed :
    paperSum (2^64 : ℕ) ((2^64)^10) 10 std5 mat5 9 = Dag.pathPacked 6 10 root32 := by
  rw [paper32_eq_weightedEval, weightedEval_packed]

theorem paper42_eq_packed :
    paperSum (2^64 : ℕ) ((2^64)^11) 12 std6 mat6 10 = Dag.pathPacked 8 11 root42 := by
  rw [paper42_eq_weightedEval, weightedEval_packed]

/-- A checked certificate with the `(3,2)` root yields the two evaluations
 of the original word sum. -/
theorem paper32_eq_checkedRow {rows : Array Dag.Row} (i : ℕ) (hi : i < rows.size)
    (h : Dag.tableOK 6 10 rows = true) (hr : (Dag.getRow rows i).state = root32) :
    paperSum (1 : ℕ) 1 10 std5 mat5 9 = (Dag.getRow rows i).count ∧
      paperSum (2^64 : ℕ) ((2^64)^10) 10 std5 mat5 9 = (Dag.getRow rows i).packed := by
  have he := Dag.table_matches_evaluation h i hi
  rw [hr] at he
  exact ⟨paper32_eq_count.trans he.1.symm, paper32_eq_packed.trans he.2.symm⟩

/-- A checked certificate with the `(4,2)` root yields the two evaluations
 of the original word sum. -/
theorem paper42_eq_checkedRow {rows : Array Dag.Row} (i : ℕ) (hi : i < rows.size)
    (h : Dag.tableOK 8 11 rows = true) (hr : (Dag.getRow rows i).state = root42) :
    paperSum (1 : ℕ) 1 12 std6 mat6 10 = (Dag.getRow rows i).count ∧
      paperSum (2^64 : ℕ) ((2^64)^11) 12 std6 mat6 10 = (Dag.getRow rows i).packed := by
  have he := Dag.table_matches_evaluation h i hi
  rw [hr] at he
  exact ⟨paper42_eq_count.trans he.1.symm, paper42_eq_packed.trans he.2.symm⟩

end Hurwitz.Reduction
