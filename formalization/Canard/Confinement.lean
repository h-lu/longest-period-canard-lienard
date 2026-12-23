module

public import Canard.GuardBounds

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

variable {fast slow : ℝ → ℝ} {eps bias center radius cap fold height lower upper duration peak west east : ℝ}
  {trace : Set Plane} {path : ℝ → Plane}

theorem Turns.cycle (turns : Turns fast slow eps bias center duration peak west east path) :
    Cycle (field fast slow eps bias) (range path) duration := by
  refine ⟨path, turns.sol, rfl, ⟨west, ?_⟩, turns.least⟩
  intro eq
  exact turns.first.ne ((congrArg Prod.fst eq).trans turns.base)

theorem Guard.orbit_height (guard : Guard fast slow eps bias center radius cap)
    (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper) (root : slow center = bias)
    (cycle : Cycle (field fast slow eps bias) trace duration) : ∀ state ∈ trace, |state.2| ≤ 7 * cap := by
  have cont := guarded_continuous control.smooth.continuous eps bias center radius
  obtain ⟨point, mem, high⟩ := cycle.compact.exists_isMaxOn cycle.nonempty cont.continuousOn
  obtain ⟨curve, sol, image, begin, _⟩ := cycle.through mem
  have localMax : IsLocalMax (guarded slow eps bias center radius ∘ curve) 0 := by
    apply Eventually.of_forall
    intro time
    simp only [Function.comp_apply, begin]
    exact high (show curve time ∈ trace from image ▸ mem_range_self time)
  have rate := localMax.hasDerivAt_eq_zero (guarded_diff control.smooth.continuous sol center radius 0)
  rw [begin] at rate
  have upperBound := guard.stationary_energy ((mul_eq_zero.mp rate).resolve_left guard.small.1.ne')
  exact fun _ here => guard.level_bound control member root ((high here).trans upperBound)

theorem Turns.horizontal_bound (turns : Turns fast slow eps bias center duration peak west east path)
    (far : ∀ pos, (pos ≤ -radius → fast pos < -cap) ∧ (radius ≤ pos → cap < fast pos))
    (vertical : ∀ state ∈ range path, |state.2| ≤ cap) : ∀ state ∈ range path, |state.1| ≤ radius := by
  have left : -radius < abscissa path west := by
    by_contra! bad
    have small := (abs_le.mp (vertical _ (mem_range_self west))).1
    exact ((far _).1 bad).not_ge (small.trans_eq turns.west_level)
  have right : abscissa path east < radius := by
    by_contra! bad
    have small := (abs_le.mp (vertical _ (mem_range_self east))).2
    exact ((far _).2 bad).not_ge (turns.east_level.symm.trans_le small)
  rintro _ ⟨time, rfl⟩
  exact abs_le.mpr ⟨left.le.trans (turns.positions time).1, (turns.positions time).2.trans right.le⟩

theorem confinement (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ size > 0, ∀ᶠ eps in 𝓝[>] 0, ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → ∀ state ∈ trace, |state.1| ≤ size ∧ |state.2| ≤ size := by
  obtain ⟨radius, _, cap, _, eventual⟩ := uniform_guard shape control
  obtain ⟨limit, high, far⟩ := far_fast shape (7 * cap)
  refine ⟨max limit (7 * cap), high.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventual] with eps ready
  intro bias mem trace duration cycle state inside
  have root := control.equilibrium_at mem
  have guard := ready bias mem _ root
  obtain ⟨curve, top, first, last, rfl, turns⟩ := turns_exist shape control guard.small.1 mem root cycle
  have vertical := guard.orbit_height control mem root cycle
  exact ⟨(turns.horizontal_bound far vertical _ inside).trans (le_max_left _ _),
    (vertical _ inside).trans (le_max_right _ _)⟩

structure Cage (fast slow : ℝ → ℝ) (eps bias center size low high : ℝ) (path : ℝ → Plane) : Prop where
  small : eps ∈ Ioc 0 1
  positive : 0 < low
  large : 0 < size
  bound : size ≤ high
  stay : ∀ time, |abscissa path time| ≤ size ∧ |altitude path time| ≤ size
  localBound : ∀ pos, |pos| ≤ size → |fast pos| ≤ high ∧ |bias - slow pos| ≤ high
  chord : ∀ pos, |pos| ≤ size → dslope slow center pos ∈ Icc low high

theorem uniform_cage (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ size > 0, ∃ low > 0, ∃ high > 0, ∀ᶠ eps in 𝓝[>] 0, ∀ bias ∈ Icc lower upper, ∀ center duration peak west east path,
      Turns fast slow eps bias center duration peak west east path → Cage fast slow eps bias center size low high path := by
  obtain ⟨size, pos, stays⟩ := confinement shape control
  obtain ⟨low, positive, bound, _, chord⟩ := control.chord_bounds pos
  obtain ⟨cap, large, localBound⟩ := field_bounds shape control size
  refine ⟨size, pos, low, positive, max cap bound, pos.trans_le (large.trans (le_max_left _ _)), ?_⟩
  filter_upwards [stays, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with eps all small
  intro bias member center duration peak west east path turns
  refine ⟨⟨turns.positive, (show eps < 1 from small).le⟩, positive, pos, large.trans (le_max_left _ _),
    fun time => all bias member _ _ turns.cycle _ (mem_range_self time), ?_, ?_⟩
  · intro point inside
    obtain ⟨first, second⟩ := localBound bias member point inside
    exact ⟨first.trans (le_max_left _ _), second.trans (le_max_left _ _)⟩
  intro point inside
  obtain ⟨first, second⟩ := chord center (turns.root.symm ▸ member) point inside
  exact ⟨first, second.trans (le_max_right _ _)⟩

end LongestPeriod.Competitor
