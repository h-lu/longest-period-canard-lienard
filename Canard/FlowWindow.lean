module

public import Canard.I41Flow
public import Canard.Model

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod

variable {State : Type} [NormedAddCommGroup State] [NormedSpace ℝ State]

def Follows (rhs : State → State) (path : ℝ → State) (window : Set ℝ) : Prop :=
  ∀ time ∈ window, HasDerivAt path (rhs (path time)) time

theorem Follows.agree {rhs : State → State} {first second : ℝ → State} {window : Set ℝ}
    (opened : IsOpen window) (connected : IsPreconnected window)
    (left : Follows rhs first window) (right : Follows rhs second window)
    (smooth : ∀ time ∈ window, ContDiffAt ℝ 1 rhs (first time))
    {base : ℝ} (member : base ∈ window) (same : first base = second base) : EqOn first second window := by
  have step (time : ℝ) (inside : time ∈ window) :
      ∀ᶠ point in 𝓝[window] time, first time = second time ↔ first point = second point := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases shared : first time = second time
    · obtain ⟨bound, tube, near, lip⟩ := (smooth time inside).exists_lipschitzOnWith
      have nearRight : tube ∈ 𝓝 (second time) := shared ▸ near
      have equal : first =ᶠ[𝓝 time] second := by
        refine ODE_solution_unique_of_eventually (v := fun _ => rhs) (s := fun _ => tube)
          (Eventually.of_forall (fun _ => lip)) ?_ ?_ shared
        · filter_upwards [opened.mem_nhds inside, (left time inside).continuousAt near] with point mem hit
          exact ⟨left point mem, hit⟩
        · filter_upwards [opened.mem_nhds inside, (right time inside).continuousAt nearRight] with point mem hit
          exact ⟨right point mem, hit⟩
      exact equal.mono fun _ eq => iff_of_true shared eq
    · have apart := ((left time inside).continuousAt.sub (right time inside).continuousAt).eventually_ne
        (sub_ne_zero.mpr shared)
      exact apart.mono fun _ ne => iff_of_false shared (sub_ne_zero.mp ne)
  intro time inside
  exact (connected.induction₂ (fun origin dest => first origin = second origin ↔ first dest = second dest)
    step (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) member inside).mp same

variable [CompleteSpace State] {Param : Type} [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [CompleteSpace Param] {rhs : Param × State → State} {tube : Set (Param × State)}
  {param : Param} {reference : ℝ → State} {start stop : ℝ}

theorem window_solution (before : start < 0) (after : 0 < stop) (opened : IsOpen tube)
    (smooth : ContDiffOn ℝ ∞ rhs tube)
    (inside : ∀ time ∈ Icc start stop, (param, reference time) ∈ tube)
    (equation : Follows (fun state => rhs (param, state)) reference (Icc start stop)) :
    ∃ path : Param × State → ℝ → State,
      (∀ᶠ data in 𝓝 (param, reference 0), path data 0 = data.2 ∧
        Follows (fun state => rhs (data.1, state)) (path data) (Ioo start stop) ∧
        ∀ time ∈ Icc start stop, (data.1, path data time) ∈ tube) ∧
      TendstoUniformlyOn path reference (𝓝 (param, reference 0)) (Icc start stop) ∧
      ∀ time ∈ Ioo start stop, ContDiffAt ℝ ∞ (fun pair : ℝ × Param × State => path pair.2 pair.1)
        (time, param, reference 0) := by
  have order := before.le.trans after.le
  have within := fun time member => (equation time member).hasDerivWithinAt (s := Icc start stop)
  obtain ⟨solution⟩ := I41.exists_parametricODESolution before.le after.le opened smooth inside rfl within
  let path := fun data time => solution.solMap data (I41.clampIcc start stop order time)
  have evaluate (data : Param × State) (time : ℝ) (member : time ∈ Icc start stop) :
      path data time = solution.solMap data ⟨time, member⟩ := by
    simp [path, I41.clampIcc, projIcc_of_mem order member]
  refine ⟨path, ?_, ?_, ?_⟩
  · filter_upwards [solution.solMap_zero, solution.solMap_derivWithin, solution.solMap_mem]
      with data initial diff member
    refine ⟨(evaluate data 0 ⟨before.le, after.le⟩).trans (initial before.le after.le), ?_, ?_⟩
    · intro time condition
      rw [evaluate data time (Ioo_subset_Icc_self condition)]
      exact (diff order ⟨time, Ioo_subset_Icc_self condition⟩).hasDerivAt
        (Icc_mem_nhds condition.1 condition.2)
    · intro time condition
      rw [evaluate data time condition]
      exact member _
  · apply tendstoUniformlyOn_iff.mpr
    intro tolerance positive
    filter_upwards [solution.contDiff_solMap.continuousAt (ball_mem_nhds _ positive)] with data near
    intro time member
    rw [evaluate data time member]
    have bound := (ContinuousMap.dist_apply_le_dist (f := solution.solMap data)
      (g := solution.solMap (param, reference 0)) ⟨time, member⟩).trans_lt (mem_ball.mp near)
    rw [dist_comm, solution.solMap_self] at bound
    exact bound
  · intro time member
    exact I41.parametricODESolution_joint_contDiffAt before after opened smooth inside rfl within solution member

theorem window_convergence {Index : Type*} {along : Filter Index} {params : Index → Param}
    {paths : Index → ℝ → State} (before : start < 0) (after : 0 < stop) (opened : IsOpen tube)
    (smooth : ContDiffOn ℝ ∞ rhs tube)
    (inside : ∀ time ∈ Icc start stop, (param, reference time) ∈ tube)
    (equation : Follows (fun state => rhs (param, state)) reference (Icc start stop))
    (paramLimit : Tendsto params along (𝓝 param))
    (initial : Tendsto (fun idx => paths idx 0) along (𝓝 (reference 0)))
    (solutions : ∀ᶠ idx in along,
      Follows (fun state => rhs (params idx, state)) (paths idx) (Ioo start stop)) :
    TendstoUniformlyOn paths reference along (Ioo start stop) := by
  obtain ⟨path, data, uniform, _⟩ := window_solution before after opened smooth inside equation
  have converges := paramLimit.prodMk_nhds initial
  refine tendstoUniformlyOn_iff.mpr fun tolerance positive => ?_
  filter_upwards [solutions, converges.eventually data,
    converges.eventually ((tendstoUniformlyOn_iff.mp uniform) _ positive)] with idx sol facts close
  have reg (time : ℝ) (member : time ∈ Ioo start stop) : ContDiffAt ℝ 1
      (fun state => rhs (params idx, state)) (path (params idx, paths idx 0) time) := by
    have joint := smooth.contDiffAt (opened.mem_nhds (facts.2.2 time (Ioo_subset_Icc_self member)))
    exact (joint.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).comp _
      (f := fun state => (params idx, state)) (by fun_prop)
  have equal := Follows.agree isOpen_Ioo isPreconnected_Ioo facts.2.1 sol reg ⟨before, after⟩ facts.1
  intro time member
  rw [← equal member]
  exact close time (Ioo_subset_Icc_self member)

end LongestPeriod
