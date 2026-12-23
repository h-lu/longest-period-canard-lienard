module

public import Canard.OutletAttenuation

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod

variable {State : Type} [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]
  {rhs : State → State} {path : ℝ → State} {region : Set State} {start stop : ℝ} {base : State}

theorem local_window (opened : IsOpen region) (smooth : ContDiffOn ℝ 1 rhs region) (inside : base ∈ region)
    (time : ℝ) : ∃ left right : ℝ, time ∈ Ioo left right ∧ ∃ trajectory : ℝ → State,
      trajectory time = base ∧ Follows rhs trajectory (Icc left right) ∧ MapsTo trajectory (Icc left right) region := by
  have regular := smooth.contDiffAt (opened.mem_nhds inside)
  obtain ⟨size, positive, duration, pos, available⟩ :=
    regular.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt time
  obtain ⟨trajectory, initial, equation⟩ := available base (mem_closedBall_self positive.le)
  have near := (equation time ⟨by linarith, by linarith⟩).continuousAt
  rw [ContinuousAt, initial] at near
  obtain ⟨before, after, mem, fits⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (near (opened.mem_nhds inside)) (Ioo_mem_nhds (sub_lt_self time pos) (lt_add_of_pos_right time pos)))
  obtain ⟨left, early, low⟩ := exists_between mem.1
  obtain ⟨right, high, late⟩ := exists_between mem.2
  have sub : Icc left right ⊆ Ioo before after := fun _ here => ⟨early.trans_le here.1, here.2.trans_lt late⟩
  exact ⟨left, right, ⟨low, high⟩, trajectory, initial, fun _ here => equation _ (fits (sub here)).2,
    fun _ here => (fits (sub here)).1⟩

theorem Follows.pad (curve : Follows rhs path (Icc start stop)) (order : start ≤ stop)
    (opened : IsOpen region) (smooth : ContDiffOn ℝ 1 rhs region) (inside : MapsTo path (Icc start stop) region) :
    ∃ left < start, ∃ right > stop, ∃ trajectory : ℝ → State,
      EqOn trajectory path (Icc start stop) ∧ Follows rhs trajectory (Icc left right) ∧
      MapsTo trajectory (Icc left right) region := by
  obtain ⟨left, _, early, past, first, earlier, initial⟩ :=
    local_window opened smooth (inside (left_mem_Icc.mpr order)) start
  obtain ⟨_, right, late, future, last, later, terminal⟩ :=
    local_window opened smooth (inside (right_mem_Icc.mpr order)) stop
  let front := splice past path start
  have matchAt : front stop = future stop := (splice_late first order).trans last.symm
  have eq : Follows rhs front (Icc left stop) := splice_deriv (rate := fun _ => rhs) first
    (fun _ mem => earlier _ (Icc_subset_Icc_right early.2.le mem)) curve
  refine ⟨left, early.1, right, late.2, splice front future stop, fun point mem =>
    (splice_early _ _ mem.2).trans (splice_late first mem.1),
    splice_deriv (rate := fun _ => rhs) matchAt eq (fun _ here => later _ (Icc_subset_Icc_left late.1.le here)), ?_⟩
  intro point mem
  rcases le_total point stop with before | after
  · rw [splice_early _ _ before]
    rcases le_total point start with one | two
    · unfold front
      rw [splice_early _ _ one]
      exact initial ⟨mem.1, one.trans early.2.le⟩
    unfold front
    rw [splice_late first two]
    exact inside ⟨two, before⟩
  rw [splice_late matchAt after]
  exact terminal ⟨late.1.le.trans after, mem.2⟩

end LongestPeriod
