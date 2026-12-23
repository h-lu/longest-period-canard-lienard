module

public import Canard.FlowPadding

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

variable {State Param : Type} [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param] [CompleteSpace Param]
  {rhs : Param × State → State} {tube : Set (Param × State)} {param : Param}
  {path : ℝ → State} {flow : Param × State → ℝ → State}
  {start stop left right time : ℝ} {data : Param × State}

def Runs (rhs : Param × State → State) (tube : Set (Param × State)) (left right : ℝ)
    (flow : Param × State → ℝ → State) (data : Param × State) :=
  flow data 0 = data.2 ∧ Follows (fun state => rhs (data.1, state)) (flow data) (Ioo left right) ∧
    ∀ time ∈ Icc left right, (data.1, flow data time) ∈ tube

omit [CompleteSpace State] [CompleteSpace Param] in
theorem sliced_smooth (opened : IsOpen tube) (smooth : ContDiffOn ℝ ∞ rhs tube)
    (param : Param) : ContDiffOn ℝ 1 (fun state => rhs (param, state)) {state | (param, state) ∈ tube} :=
  fun point mem => (((smooth.contDiffAt (opened.mem_nhds mem)).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).comp
    point (f := fun state => (param, state)) (by fun_prop)).contDiffWithinAt

theorem Runs.smooth (opened : IsOpen tube) (reg : ContDiffOn ℝ ∞ rhs tube)
    (before : left < 0) (after : 0 < right) (valid : ∀ᶠ input in 𝓝 data, Runs rhs tube left right flow input)
    (inside : time ∈ Ioo left right) :
    ContDiffAt ℝ ∞ (fun pair : ℝ × Param × State => flow pair.2 pair.1) (time, data) := by
  obtain ⟨first, long, early⟩ := exists_between (lt_min before inside.1)
  obtain ⟨last, late, short⟩ := exists_between (max_lt after inside.2)
  obtain ⟨one, firstMem⟩ := lt_min_iff.mp early
  obtain ⟨two, lastMem⟩ := max_lt_iff.mp late
  have sub : Icc first last ⊆ Ioo left right := fun _ mem => ⟨long.trans_le mem.1, mem.2.trans_lt short⟩
  have sol := valid.self_of_nhds
  obtain ⟨localFlow, near, _, regular⟩ := window_solution (reference := flow data) (param := data.1)
    one two opened reg (fun _ mem => sol.2.2 _ (Ioo_subset_Icc_self (sub mem))) (fun _ mem => sol.2.1 _ (sub mem))
  rw [sol.1, Prod.mk.eta] at near regular
  apply (regular time ⟨firstMem, lastMem⟩).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst (Ioo_mem_nhds firstMem lastMem), continuousAt_snd (valid.and near)]
    with pair mem inputs
  have safe : IsOpen {state | (pair.2.1, state) ∈ tube} := opened.preimage (continuous_const.prodMk continuous_id)
  exact Follows.agree isOpen_Ioo isPreconnected_Ioo (first := flow pair.2)
    (rhs := fun state => rhs (pair.2.1, state))
    (fun _ member => inputs.1.2.1 _ (sub (Ioo_subset_Icc_self member))) inputs.2.2.1
    (fun _ member => (sliced_smooth opened reg _).contDiffAt (safe.mem_nhds
      (inputs.1.2.2 _ (Ioo_subset_Icc_self (sub (Ioo_subset_Icc_self member))))))
    (show (0 : ℝ) ∈ Ioo first last from ⟨one, two⟩) (inputs.1.1.trans inputs.2.1.symm) mem

structure SmoothWindow (rhs : Param × State → State) (tube : Set (Param × State)) (param : Param)
    (path : ℝ → State) (start stop left right : ℝ) (flow : Param × State → ℝ → State) : Prop where
  before : left < start
  after : stop < right
  center : EqOn (flow (param, path 0)) path (Icc start stop)
  nearby : ∀ᶠ data in 𝓝 (param, path 0), Runs rhs tube left right flow data ∧
    ∀ time ∈ Ioo left right, ContDiffAt ℝ ∞ (fun pair : ℝ × Param × State => flow pair.2 pair.1) (time, data)

theorem smooth_window (opened : IsOpen tube) (smooth : ContDiffOn ℝ ∞ rhs tube) (zero : (0 : ℝ) ∈ Icc start stop)
    (safe : ∀ time ∈ Icc start stop, (param, path time) ∈ tube)
    (sol : Follows (fun state => rhs (param, state)) path (Icc start stop)) :
    ∃ left right flow, SmoothWindow rhs tube param path start stop left right flow := by
  have openSlice : IsOpen {state | (param, state) ∈ tube} := opened.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨left, early, right, late, padded, same, eq, inside⟩ := sol.pad (zero.1.trans zero.2) openSlice
    (sliced_smooth opened smooth _) safe
  have before := early.trans_le zero.1
  have after := zero.2.trans_lt late
  obtain ⟨flow, near, uniform, reg⟩ := window_solution before after opened smooth (param := param)
    (reference := padded) (fun _ mem => inside mem) eq
  refine ⟨left, right, flow, early, late, ?_, ?_⟩
  · rw [← same zero]
    intro time mem
    have within : time ∈ Ioo left right := ⟨early.trans_le mem.1, mem.2.trans_lt late⟩
    have cont := ((reg _ within).comp (param, padded 0) (f := fun data => (time, data)) (by fun_prop)).continuousAt
    exact (tendsto_nhds_unique cont (uniform.tendsto_at (Ioo_subset_Icc_self within))).trans (same mem)
  rw [← same zero]
  exact near.eventually_nhds.mono fun _ good => ⟨good.self_of_nhds, fun _ mem =>
    Runs.smooth opened smooth before after (flow := flow) good mem⟩

end LongestPeriod
