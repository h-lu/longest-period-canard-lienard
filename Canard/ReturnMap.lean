module

public import Canard.FirstTransit
public import Canard.PeriodIntegral

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace LongestPeriod

structure ReturnArc (rhs : Plane → Plane) (sectionX initial final duration : ℝ) (window : Set ℝ)
    (path : ℝ → Plane) : Prop where
  positive : 0 < duration
  sol : Follows rhs path (Icc 0 duration)
  begins : path 0 = (sectionX, initial)
  ends : path duration = (sectionX, final)
  avoids : ∀ time ∈ Ioo 0 duration, ∀ level ∈ window, path time ≠ (sectionX, level)

structure ReturnMap (fast slow : ℝ → ℝ) (eps bias : ℝ) (point : Plane) (duration : ℝ)
    (clock target : Plane → ℝ) : Prop where
  transverse : crossingSpeed fast point ≠ 0
  hit : clock (bias, point.2) = duration
  fixed : target (bias, point.2) = point.2
  smooth : ∀ᶠ data in 𝓝 (bias, point.2), ContDiffAt ℝ ∞ clock data ∧ ContDiffAt ℝ ∞ target data
  first : ∃ window ∈ 𝓝 point.2, ∀ᶠ data in 𝓝 (bias, point.2), ∃ path,
    ReturnArc (field fast slow eps data.1) point.1 data.2 (target data) (clock data) window path

variable {rhs : Plane → Plane} {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ}
  {sectionX initial final level later : ℝ} {window region : Set ℝ} {path other : ℝ → Plane}
  {clock target alternative value : Plane → ℝ} {point : Plane} {trace : Set Plane}

theorem VerticalTransit.return_map {start stop : ℝ} {evolve : Evolution}
    (pass : VerticalTransit evolve bias duration (path 0) (path 0) clock target)
    (flow : FlowPatch fast slow eps bias start stop path evolve) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (sol : Solves (field fast slow eps bias) path)
    (least : IsLeast (periods path) duration) (short : duration < stop)
    (transverse : crossingSpeed fast (path 0) ≠ 0) :
    ReturnMap fast slow eps bias (path 0) duration clock target := by
  obtain ⟨window, near, misses⟩ := pass.first flow shape control sol least short transverse
  refine ⟨transverse, pass.hit, pass.endpoint, pass.smooth, window, near, ?_⟩
  have active : ∀ᶠ data in 𝓝 (bias, (path 0).2), clock data ∈ Ioo 0 stop :=
    pass.smooth.self_of_nhds.1.continuousAt (Ioo_mem_nhds (pass.hit.symm ▸ least.1.1) (pass.hit.symm ▸ short))
  filter_upwards [flow.near_launch, pass.arrives, misses, active] with data valid arrives avoids length
  refine ⟨evolve (launch (path 0).1 data), length.1, ?_, valid.1, arrives, avoids⟩
  exact fun _ mem => valid.2 _ ⟨flow.before.trans_le mem.1, mem.2.trans_lt length.2⟩

theorem Follows.shared (sol : Follows rhs path (Icc 0 duration)) (more : Follows rhs other (Icc 0 later))
    (smooth : ContDiff ℝ 1 rhs) (same : path 0 = other 0) {time : ℝ}
    (valid : time ∈ Icc 0 duration) (inside : time ≤ later) : path time = other time := by
  have left : Follows rhs path (Icc 0 time) := fun _ mem => sol _ (Icc_subset_Icc_right valid.2 mem)
  have right : Follows rhs other (Icc 0 time) := fun _ mem => more _ (Icc_subset_Icc_right inside mem)
  have compact := (isCompact_Icc.image_of_continuousOn (HasDerivAt.continuousOn left)).union
    (isCompact_Icc.image_of_continuousOn (HasDerivAt.continuousOn right))
  obtain ⟨_, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
    smooth.locallyLipschitz.locallyLipschitzOn
  have bound := left.distance right lip (fun _ mem => Or.inl (mem_image_of_mem _ mem))
    (fun _ mem => Or.inr (mem_image_of_mem _ mem)) (left_mem_Icc.mpr valid.1) (right_mem_Icc.mpr valid.1)
  rw [same, dist_self, zero_mul] at bound
  exact dist_le_zero.mp bound

theorem ReturnArc.earliest (arc : ReturnArc rhs sectionX initial final duration window path)
    (second : ReturnArc rhs sectionX initial level later region other)
    (smooth : ContDiff ℝ 1 rhs) (inside : level ∈ window) : duration ≤ later := by
  by_contra! short
  exact arc.avoids _ ⟨second.positive, short⟩ level inside ((arc.sol.shared second.sol smooth
    (arc.begins.trans second.begins.symm) ⟨second.positive.le, short.le⟩ le_rfl).trans second.ends)

theorem ReturnArc.cycle (arc : ReturnArc rhs sectionX initial initial duration window path)
    (inside : initial ∈ window) : Cycle rhs (path '' Icc 0 duration) duration := by
  obtain ⟨full, sol, periodic, same, covers⟩ := arc.sol.periodize arc.positive (arc.ends.trans arc.begins.symm)
  have different (time : ℝ) (mem : time ∈ Ioo 0 duration) : full time ≠ full 0 := by
    rw [same (Ioo_subset_Icc_self mem), same (left_mem_Icc.mpr arc.positive.le), arc.begins]
    exact arc.avoids time mem initial inside
  refine ⟨full, sol, covers, ⟨duration / 2, different _ ⟨half_pos arc.positive, half_lt_self arc.positive⟩⟩,
    ⟨arc.positive, periodic⟩, ?_⟩
  rintro candidate ⟨pos, period⟩
  by_contra! short
  exact different _ ⟨pos, short⟩ (by simpa using period 0)

theorem ReturnMap.unique (first : ReturnMap fast slow eps bias point duration clock target)
    (last : ReturnMap fast slow eps bias point duration alternative value)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∀ᶠ data in 𝓝 (bias, point.2), clock data = alternative data ∧ target data = value data := by
  obtain ⟨window, near, left⟩ := first.first
  obtain ⟨region, close, right⟩ := last.first
  have one : Tendsto target (𝓝 (bias, point.2)) (𝓝 point.2) :=
    by simpa only [first.fixed] using first.smooth.self_of_nhds.2.continuousAt.tendsto
  have two : Tendsto value (𝓝 (bias, point.2)) (𝓝 point.2) :=
    by simpa only [last.fixed] using last.smooth.self_of_nhds.2.continuousAt.tendsto
  filter_upwards [left, right, one close, two near] with data earlier later firstIn lastIn
  obtain ⟨path, firstArc⟩ := earlier
  obtain ⟨other, lastArc⟩ := later
  have smooth : ContDiff ℝ 1 (field fast slow eps data.1) :=
    (smooth_field shape.smooth control.smooth _ _).of_le (by simp)
  have eq := (firstArc.earliest lastArc smooth lastIn).antisymm (lastArc.earliest firstArc smooth firstIn)
  have reached := firstArc.sol.shared lastArc.sol smooth (firstArc.begins.trans lastArc.begins.symm)
    (right_mem_Icc.mpr firstArc.positive.le) eq.le
  rw [firstArc.ends, eq, lastArc.ends] at reached
  exact ⟨eq, congrArg Prod.snd reached⟩

theorem Cycle.through (cycle : Cycle rhs trace duration) (inside : point ∈ trace) :
    ∃ path, Solves rhs path ∧ range path = trace ∧ path 0 = point ∧ IsLeast (periods path) duration := by
  obtain ⟨path, sol, rfl, _, least⟩ := cycle
  obtain ⟨phase, rfl⟩ := inside
  refine ⟨_, sol.shift phase, ?_, by simp, ?_⟩
  · exact Set.ext fun state => ⟨fun ⟨time, eq⟩ => ⟨time + phase, eq⟩,
      fun ⟨time, eq⟩ => ⟨time - phase, by simpa only [sub_add_cancel] using eq⟩⟩
  · rwa [← periods_shift (path := path) phase (fun _ => rfl)]

theorem Cycle.transverse (cycle : Cycle (field fast slow eps bias) trace duration) :
    ∃ point ∈ trace, crossingSpeed fast point ≠ 0 := by
  obtain ⟨path, sol, rfl, ⟨time, diff⟩, _⟩ := cycle
  by_contra! all
  have fixed (tick : ℝ) : (path tick).2 = fast (path tick).1 := sub_eq_zero.mp (all _ (mem_range_self tick))
  have same := is_const_of_deriv_eq_zero (f := fun tick => (path tick).1)
    (fun tick => (sol.horizontal tick).differentiableAt)
    (fun tick => (sol.horizontal tick).deriv.trans (all _ (mem_range_self tick))) time 0
  exact diff (Prod.ext same (by rw [fixed, fixed, same]))

end LongestPeriod
