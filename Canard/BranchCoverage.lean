module

public import Canard.BranchLimit

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Branch

variable {Index : Type*} {along : Filter Index} {curve speed : ℝ → ℝ} {cut root level start : ℝ}
  {station : Station curve speed cut root level} {widths biases entries starts stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem Runs.regular (runs : Runs along station start widths biases entries starts stops paths)
    {pos : ℝ} (inside : pos ∈ Ioo cut root) :
    Approached along (fun idx => arc (entries idx) (stops idx) (paths idx)) (pos, curve pos) := by
  have valid : pos ∈ Icc station.lo station.hi :=
    ⟨(station.window.inside.1.trans inside.1).le, (inside.2.trans station.inner.2).le⟩
  have first := station.box.mono (Ioo_subset_Icc_self station.window.inside) valid inside.1
  have last := (station.box.mono valid ⟨valid.1.trans inside.2.le, station.inner.2.le⟩ inside.2).trans_eq station.exactLevel
  let time := level - curve pos
  have positive : 0 < time := sub_pos.mpr last
  have before := runs.stop_limit.eventually_const_lt (show time < level - curve cut by unfold time; linarith)
  have gapZero := runs.gap_limit (clocks := fun _ => time) positive
    (before.mono fun _ bound => ⟨le_rfl, bound.le⟩)
  have heightLimit : Tendsto (fun idx => entries idx - time) along (𝓝 (curve pos)) := by
    simpa [time] using runs.near.sub_const time
  have error := ((gapZero.add heightLimit).sub_const (curve pos)).abs.div_const station.small
  rw [zero_add, sub_self, abs_zero, zero_div] at error
  have limit : Tendsto (fun idx => paths idx time) along (𝓝 pos) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ error
    filter_upwards [runs.valid, before] with idx run good
    rw [Real.dist_eq, gap, sub_add_cancel, le_div_iff₀' station.box.positive]
    exact secant_lower station.box.diff station.box.slopes valid
      (run.track.bounded ⟨positive.le, (good.trans run.inside.2).le⟩)
  exact approached_of_tendsto (before.mono fun _ good => ⟨time, ⟨positive.le, good.le⟩, rfl⟩)
    (limit.prodMk_nhds heightLimit)

theorem Runs.graph (runs : Runs along station start widths biases entries starts stops paths)
    {pos : ℝ} (inside : pos ∈ Icc cut root) :
    Approached along (fun idx => arc (entries idx) (stops idx) (paths idx)) (pos, curve pos) := by
  have dense : (pos, curve pos) ∈ closure ((fun coord => (coord, curve coord)) '' Ioo cut root) := by
    apply image_closure_subset_closure_image (continuous_id'.prodMk station.box.smooth.continuous)
    rw [closure_Ioo station.inner.1.ne]
    exact mem_image_of_mem _ inside
  refine approached_closure ?_ _ dense
  rintro _ ⟨coord, valid, rfl⟩
  exact runs.regular valid

theorem Runs.flat (runs : Runs along station start widths biases entries starts stops paths)
    {pos : ℝ} (inside : pos ∈ Icc start root) :
    Approached along (fun idx => arc (entries idx) (stops idx) (paths idx)) (pos, level) := by
  have peak := runs.graph (right_mem_Icc.mpr station.inner.1.le)
  rw [station.exactLevel] at peak
  rcases inside.2.eq_or_lt with rfl | earlier
  · exact peak
  rcases inside.1.eq_or_lt with rfl | after
  · refine approached_of_tendsto ?_ (runs.begins.prodMk_nhds runs.near)
    filter_upwards [runs.valid] with idx run
    exact ⟨0, left_mem_Icc.mpr (station.window.long.trans run.inside.1).le, by simp [run.start]⟩
  intro region opened here
  obtain ⟨radius, positive, subset⟩ := isOpen_iff.mp opened _ here
  have near := peak (Ioi pos ×ˢ Ioi (level - radius)) (isOpen_Ioi.prod isOpen_Ioi)
    ⟨earlier, sub_lt_self level positive⟩
  filter_upwards [runs.valid, near, runs.begins.eventually_lt_const after,
    runs.near.eventually_lt_const (lt_add_of_pos_right level positive)] with idx run hit small close
  obtain ⟨_, ⟨time, mem, rfl⟩, high, low⟩ := hit
  change pos < paths idx time at high
  change level - radius < entries idx - time at low
  have sub := Icc_subset_Icc_right (b := (0 : ℝ)) (mem.2.trans run.inside.2.le)
  obtain ⟨clock, valid, whereAt⟩ := intermediate_value_Icc mem.1 (run.track.continuous.mono sub)
    (show pos ∈ Icc (paths idx 0) (paths idx time) from ⟨run.start.trans_le small.le, high.le⟩)
  refine ⟨(pos, entries idx - clock), ⟨clock, Icc_subset_Icc_right mem.2 valid, Prod.ext whereAt rfl⟩, subset ?_⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq]
  exact ⟨positive, abs_lt.mpr ⟨by linarith [valid.2], by linarith [valid.1]⟩⟩

theorem Runs.limit (runs : Runs along station start widths biases entries starts stops paths) :
    SetLimit along (fun idx => arc (entries idx) (stops idx) (paths idx)) (limitArc curve cut root level start) := by
  refine ⟨runs.upper, ?_⟩
  rintro _ (⟨pos, inside, rfl⟩ | ⟨pos, inside, rfl⟩)
  · exact runs.graph inside
  · exact runs.flat inside

theorem Runs.root_limit (runs : Runs along station root widths biases entries starts stops paths) :
    SetLimit along (fun idx => arc (entries idx) (stops idx) (paths idx)) (graphPiece curve cut root) := by
  have includes : graphPiece (fun _ => level) root root ⊆ graphPiece curve cut root := by
    rintro _ ⟨pos, mem, rfl⟩
    rw [Icc_self, mem_singleton_iff] at mem
    exact ⟨root, right_mem_Icc.mpr station.inner.1.le, Prod.ext mem.symm station.exactLevel⟩
  simpa only [limitArc, union_eq_self_of_subset_right includes] using runs.limit

theorem reflect_graph {fast : ℝ → ℝ} : reflect '' graphPiece (mirror fast) cut root = graphPiece fast (-root) (-cut) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨pos, mem, rfl⟩, rfl⟩
    exact ⟨-pos, ⟨neg_le_neg mem.2, neg_le_neg mem.1⟩, rfl⟩
  · rintro _ ⟨pos, mem, rfl⟩
    exact ⟨(-pos, mirror fast (-pos)), ⟨-pos, ⟨le_neg.mpr mem.2, neg_le.mp mem.1⟩, rfl⟩,
      by simp [reflect, mirror]⟩

theorem Runs.reflected {fast slow : ℝ → ℝ}
    {station : Station (mirror fast) (reverseSpeed slow) cut root level}
    (runs : Runs along station root widths biases entries starts stops paths) :
    SetLimit along (fun idx => reflect '' arc (entries idx) (stops idx) (paths idx)) (graphPiece fast (-root) (-cut)) := by
  rw [← reflect_graph]
  exact runs.root_limit.image (graphPiece_compact station.box.smooth.continuous _ _)
    (tendsto_const_nhds (x := (0 : ℝ))) (func := fun _ => reflect)
    (fun _ _ => by unfold Function.uncurry reflect; fun_prop)

end LongestPeriod.Branch
