module

public import Canard.JumpChannel

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Jump

def time (fast path : ℝ → ℝ) (start stop : ℝ) := ∫ pos in start..stop, (path pos - fast pos)⁻¹

variable {fast slow path other entries : ℝ → ℝ} {fold height start stop eps bias target entry initial scale : ℝ}
  {channel : Channel fast slow height start stop}

theorem Channel.Run.continuous (run : channel.Run eps bias entry path) : ContinuousOn path (Icc start stop) :=
  HasDerivAt.continuousOn run.equation

theorem Channel.Run.stability (run : channel.Run eps bias entry path)
    (second : channel.Run eps target initial other) (pos : 0 < eps) (tiny : |bias| ≤ 1) (near : |target| ≤ 1)
    (short : eps * channel.cost ≤ 1 / 2) : ∀ coord ∈ Icc start stop,
    |path coord - other coord| ≤ 2 * |entry - initial| + 2 * (eps * channel.cost) * |bias - target| := by
  obtain ⟨peak, mem, max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr channel.order.le)
    (run.continuous.sub second.continuous).abs
  have bound (coord : ℝ) (inside : coord ∈ Icc start stop) : |path coord - other coord| ≤ |path peak - other peak| :=
    max inside
  have estimate := variation (path := fun coord => path coord - other coord) channel.order.le
    (mul_nonneg pos.le (mul_nonneg channel.large.le
      (add_nonneg (abs_nonneg (bias - target)) (abs_nonneg (path peak - other peak)))))
    (fun coord inside => (run.equation coord inside).sub (second.equation coord inside))
    (fun coord inside => by
      rw [← mul_sub, abs_mul, abs_of_pos pos]
      refine mul_le_mul_of_nonneg_left ?_ pos.le
      exact (channel.lipschitz _ _ tiny near _ inside _ (run.bounded inside) _ (second.bounded inside)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (bound coord inside)) channel.large.le)) peak mem
  rw [run.begins, second.begins, show eps * (channel.size * (|bias - target| + |path peak - other peak|)) *
      (stop - start) = eps * channel.cost * (|bias - target| + |path peak - other peak|) by unfold cost; ring] at estimate
  intro coord inside
  refine (bound coord inside).trans ?_
  linarith only [estimate, mul_le_mul_of_nonneg_right short (abs_nonneg (path peak - other peak)),
    show |path peak - other peak| ≤ |path peak - other peak - (entry - initial)| + |entry - initial| by
      simpa using abs_sub_le (path peak - other peak) (entry - initial) 0]

theorem Channel.Run.physical (run : channel.Run eps bias entry path) (shape : H1 fast fold height) :
    TraceSegment (field fast slow eps bias) (graphPiece path start stop) (start, entry) (stop, path stop)
      (time fast path start stop) := by
  have good (coord : ℝ) (mem : coord ∈ Icc start stop) : 0 < path coord - fast coord :=
    sub_pos.mpr ((channel.gap _ mem).trans_le (run.bounded mem).1)
  rw [← run.begins]
  apply time_change (curve := fun coord => (coord, path coord)) (rate := fun coord => (path coord - fast coord)⁻¹)
    channel.order ((run.continuous.sub shape.smooth.continuous.continuousOn).inv₀ (fun _ mem => (good _ mem).ne'))
    (fun _ mem => inv_pos.mpr (good _ mem))
  intro coord mem
  apply ((hasDerivAt_id' coord).prodMk (run.equation _ mem)).congr_deriv
  have safe := good coord mem
  ext <;> simp only [field, velocity, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp

theorem Channel.Run.avoid (run : channel.Run eps bias entry path) :
    Central.avoidsLowerRay (graphPiece path start stop) := by
  rintro _ ⟨coord, mem, rfl⟩ _
  exact (sub_pos.mpr channel.high).le.trans (run.bounded mem).1

theorem Channel.transfer (channel : Channel fast slow height start stop) (scale : ℝ) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, scale * eps ≤ 1 ∧ ∀ entries : ℝ → ℝ,
      ContinuousOn entries (Central.window scale eps) →
      (∀ bias ∈ Central.window scale eps, |entries bias - height| ≤ channel.margin / 2) →
      ∃ paths : ℝ → ℝ → ℝ, (∀ bias ∈ Central.window scale eps, channel.Run eps bias (entries bias) (paths bias)) ∧
        ContinuousOn (fun bias => paths bias stop) (Central.window scale eps) := by
  have small : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have tiny : Tendsto (fun eps : ℝ => scale * eps) (𝓝[>] 0) (𝓝 0) := by simpa using small.const_mul scale
  have short : Tendsto (fun eps : ℝ => eps * channel.cost) (𝓝[>] 0) (𝓝 0) := by simpa using small.mul_const channel.cost
  filter_upwards [self_mem_nhdsWithin, tiny.eventually (ge_mem_nhds zero_lt_one),
    short.eventually (ge_mem_nhds (half_pos channel.positive)), short.eventually (ge_mem_nhds (half_pos zero_lt_one))]
    with eps pos size gap tight
  refine ⟨size, ?_⟩
  intro entries cont near
  have bounded (bias : ℝ) (mem : bias ∈ Central.window scale eps) : |bias| ≤ 1 := (abs_le.mpr mem).trans size
  choose! paths run using fun bias mem => channel.run pos (bounded bias mem) gap (near bias mem)
  refine ⟨paths, run, ?_⟩
  intro bias mem
  have approach : Tendsto (fun target : ℝ => 2 * |entries target - entries bias| +
      2 * (eps * channel.cost) * |target - bias|) (𝓝[Central.window scale eps] bias) (𝓝 0) := by
    have limit : ContinuousWithinAt (fun target => 2 * |entries target - entries bias| +
        2 * (eps * channel.cost) * |target - bias|) (Central.window scale eps) bias := by
      have := cont bias mem
      fun_prop
    simpa using limit.tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ approach
  filter_upwards [self_mem_nhdsWithin] with target inside
  rw [Real.dist_eq]
  exact (run target inside).stability (run bias mem) pos (bounded _ inside) (bounded _ mem) tight _
    (right_mem_Icc.mpr channel.order.le)

theorem Channel.limit {Index : Type*} {along : Filter Index} {eps biases entries : Index → ℝ}
    {paths : Index → ℝ → ℝ} (channel : Channel fast slow height start stop) (left : fold < start)
    (small : Tendsto eps along (𝓝[>] 0)) (near : Tendsto entries along (𝓝 height))
    (valid : ∀ᶠ idx in along, |biases idx| ≤ 1 ∧ channel.Run (eps idx) (biases idx) (entries idx) (paths idx)) :
    SetLimit along (fun idx => Blowup.liftSet fold height (eps idx) (graphPiece (paths idx) start stop))
      (Blowup.liftSet fold height 0 (graphPiece (fun _ => height) start stop)) := by
  have zero := small.mono_right nhdsWithin_le_nhds
  have bound : Tendsto (fun idx => |height - entries idx| + eps idx * channel.cost) along (𝓝 0) := by
    simpa using (near.const_sub height).abs.add (zero.mul_const channel.cost)
  have actual := graph_perturbation (errors := fun idx pos => height - paths idx pos)
    (start := start) (stop := stop) (func := fun _ => height) continuous_const bound (by
      filter_upwards [valid, small.eventually self_mem_nhdsWithin] with idx run pos
      intro coord inside
      exact (abs_sub_le _ (entries idx) _).trans (add_le_add le_rfl
        (by rw [abs_sub_comm]; exact run.2.estimate pos run.1 coord inside)))
  simp only [sub_sub_cancel] at actual
  apply actual.lift (graphPiece_compact continuous_const _ _) zero
  rintro ⟨coord, inside, eq⟩
  exact left.not_ge (inside.1.trans_eq (show coord = fold from congrArg Prod.fst eq))

end LongestPeriod.Jump
