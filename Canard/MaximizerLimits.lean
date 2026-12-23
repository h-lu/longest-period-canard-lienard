module

public import Canard.Competition

@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
namespace LongestPeriod.Passage
open Competitor Blowup

variable {fast slow : ℝ → ℝ} {fold height lower upper boundary coeff threshold depth size cost : ℝ} {order : ℕ}
  {labels biases periods minima : ℝ → ℝ} {traces : ℝ → Set Plane}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem CriticalWindow.winner_limits {Index : Type*} {along : Filter Index} {eps times targets : Index → ℝ}
    {orbits : Index → Set Plane} (window : CriticalWindow route laps lower upper order threshold depth size cost)
    (atlas : Atlas route laps) (inputs : LocalData fast slow fold height lower upper order coeff)
    (small : Tendsto eps along (𝓝[>] 0))
    (winners : ∀ᶠ idx in along, Winner route laps threshold depth (eps idx) (times idx) (targets idx) (orbits idx) (times idx)) :
    Tendsto targets along (𝓝 0) ∧ Tendsto (fun idx => hausdorffDist (orbits idx) (gamma fast fold height)) along (𝓝 0) ∧
      Tendsto (fun idx => hausdorffDist (liftSet fold height (eps idx) (orbits idx)) (liftedLimit fast fold height))
        along (𝓝 0) ∧
      (fun idx => times idx - periodModel fast slow fold height (cubeRoot (eps idx))) =O[along] (fun _ => (1 : ℝ)) := by
  obtain ⟨marks, actual⟩ := eventually_select (winners.mono fun _ winner => (winner.resolve_left (lt_irrefl _)).2)
  have inside := actual.mono fun _ data => data.1.1
  have zero := actual.mono fun _ data => data.1.local_max.deriv_eq_zero
  have family := window.family small inside zero atlas inputs
  refine ⟨family.bias.congr' (actual.mono fun _ data => data.2.1.1), family.planar.congr' ?_,
    family.lifted.congr' ?_, IsBigO.of_bound cost ?_⟩
  · filter_upwards [actual] with idx data
    rw [data.2.1.2.1]
  · filter_upwards [actual] with idx data
    rw [data.2.1.2.1]
  filter_upwards [actual, small.eventually window.works] with idx data ready
  rw [← data.2.1.2.2, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact (ready _ data.1.1).2.2.2 data.1.local_max.deriv_eq_zero

theorem DeepPeak.unique_within (peak : DeepPeak fast slow fold height lower upper boundary labels biases periods minima traces)
    (inputs : LocalData fast slow fold height lower upper 0 coeff) :
    ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      separation fast fold height (biases eps) (traces eps) < radius ∧
      ∀ bias trace duration, Cycle (field fast slow eps bias) trace duration →
        separation fast fold height bias trace < radius →
        Defeats (periods eps) (biases eps) (traces eps) duration bias trace := by
  obtain ⟨wide, positive, all⟩ := fixed_neighborhood (property := fun eps bias trace duration =>
    Defeats (periods eps) (biases eps) (traces eps) duration bias trace) inputs.shape inputs.bias (peak.beats_near inputs)
  have small := lt_min positive (lt_min (neg_pos.mpr inputs.bias.lowerNeg) inputs.bias.upperPos)
  refine ⟨_, small, ?_⟩
  filter_upwards [peak.separation_limit.eventually_lt_const small, all] with eps near ready
  refine ⟨near, ?_⟩
  intro bias trace duration cycle close
  obtain ⟨first, last⟩ := lt_min_iff.mp close
  obtain ⟨left, right⟩ := lt_min_iff.mp ((le_max_left _ _).trans_lt last)
  exact ready bias ⟨by linarith [neg_le_abs bias], (le_abs_self bias).trans right.le⟩ trace duration cycle first

theorem zero_order_longest (inputs : LocalData fast slow fold height lower upper 0 coeff) :
    ∃ (labels biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane),
      SharpFamily fast slow fold height lower upper labels biases periods minima traces ∧
      (fun eps => periods eps - periodModel fast slow fold height (cubeRoot eps)) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) ∧
      (∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        separation fast fold height (biases eps) (traces eps) < radius ∧
        ∀ bias trace duration, Cycle (field fast slow eps bias) trace duration →
          separation fast fold height bias trace < radius →
          Defeats (periods eps) (biases eps) (traces eps) duration bias trace) ∧
      (Gaps fast slow fold height lower → ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
        Cycle (field fast slow eps bias) trace duration →
          Defeats (periods eps) (biases eps) (traces eps) duration bias trace) := by
  obtain ⟨_, _, _, _, _, _, peak⟩ := deep_peak inputs
  exact ⟨_, _, _, _, _, peak.toSharpFamily, peak.period_expansion inputs, peak.unique_within inputs, peak.global inputs⟩

end LongestPeriod.Passage
