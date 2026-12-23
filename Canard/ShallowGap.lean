module

public import Canard.UniqueCritical

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper center west east top boundary radius : ℝ}
  {along : Filter Sample}

theorem Cluster.shallow_west [along.NeBot] (limits : Cluster along fast slow fold height lower upper center west east top)
    (no : ∀ᶠ sample in along, ¬ Deep fold height boundary sample.eps sample.trace) : fold ≤ west := by
  by_contra! before
  have high : Tendsto (fun sample => height - sample.delta ^ 2 * boundary) along (𝓝 height) := by
    simpa using (((limits.delta.mono_right nhdsWithin_le_nhds).pow 2).mul_const boundary).const_sub height
  have bound : height ≤ fast west := by
    apply le_of_tendsto_of_tendsto high ((limits.shape.smooth.continuous.tendsto _).comp limits.first)
    filter_upwards [limits.valid, no, limits.first.eventually_lt_const before] with sample valid shallow left
    exact (valid.shallow_height limits.shape limits.control shallow (Ioo_subset_Icc_self valid.turns.outward.inside)
      left).trans_eq valid.turns.west_level
  exact (limits.shape.left_mono before.le le_rfl before).not_ge (bound.trans' limits.shape.top.le)

theorem Cluster.shallow_turns [along.NeBot] (limits : Cluster along fast slow fold height lower upper center west east top)
    (no : ∀ᶠ sample in along, ¬ Deep fold height boundary sample.eps sample.trace)
    (long : slowTime fast slow fold height ≤ itinerary fast slow fold center west top) :
    center = 0 ∧ west = fold ∧ east = right fast height ∧ top = height := by
  have inside := limits.shallow_west no
  have zero : center = 0 := by
    apply limits.center_location.2.eq_of_not_lt
    intro negative
    have left := limits.location.1.trans_lt negative
    have less := limits.shape.mid_anti (show west ∈ Icc fold 0 from ⟨inside, left.le⟩)
      (right_mem_Icc.mpr limits.shape.negative.le) left
    exact less.ne (limits.shape.bottom.trans (limits.west_zero negative).symm)
  have full : top = height := by
    apply limits.location.2.2.2.eq_of_not_lt
    intro small
    rw [limits.headless_value zero inside] at long
    exact (headless_gap limits.shape limits.control ⟨limits.nonnegative, small⟩).not_ge long
  have same := limits.peak_height.trans (ite_eq_right inside.not_gt)
  have hit := limits.shape.mid_anti.injOn (show west ∈ Icc fold 0 from ⟨inside, limits.location.1.trans_eq zero⟩)
    (left_mem_Icc.mpr limits.shape.negative.le) (same.symm.trans (full.trans limits.shape.top.symm))
  exact ⟨zero, hit, limits.right_turn.trans (congrArg (right fast) full), full⟩

theorem shallow_gap (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (boundary : ℝ) (pos : 0 < radius) :
    ∃ gap > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → ¬ Deep fold height boundary eps trace →
      radius ≤ separation fast fold height bias trace → eps * duration ≤ slowTime fast slow fold height - gap :=
  period_gap_for shape control (fun eps trace => ¬ Deep fold height boundary eps trace)
    (fun limits => limits.shallow_turns) pos

theorem nearby_period (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    Tendsto Sample.period (nearby fast slow fold height lower upper) (𝓝 (slowTime fast slow fold height)) := by
  rcases (nearby fast slow fold height lower upper).eq_or_neBot with empty | nonempty
  · rw [empty]; exact tendsto_bot
  have countable : (nearby fast slow fold height lower upper).IsCountablyGenerated := by unfold nearby; infer_instance
  have limits := nearby_cluster shape control
  rw [← limits.headless_value rfl le_rfl]
  exact limits.period_limit

theorem period_band (shape : H1 fast fold height) (control : H2 slow fold lower upper) {tol : ℝ} (pos : 0 < tol) :
    ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → separation fast fold height bias trace < radius →
      eps * duration ∈ Ioo (slowTime fast slow fold height - tol) (slowTime fast slow fold height + tol) :=
  fixed_neighborhood (property := fun eps _ _ duration => eps * duration ∈
    Ioo (slowTime fast slow fold height - tol) (slowTime fast slow fold height + tol)) shape control
    ((nearby_period shape control).eventually (Ioo_mem_nhds (sub_lt_self _ pos) (lt_add_of_pos_right _ pos)))

end LongestPeriod.Competitor
