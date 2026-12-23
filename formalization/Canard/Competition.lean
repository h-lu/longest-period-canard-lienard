module

public import Canard.VanDerPolLongest

@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
namespace LongestPeriod.Passage
open Competitor Blowup

variable {fast slow : ℝ → ℝ} {fold height lower upper boundary coeff threshold depth size cost : ℝ} {order : ℕ}
  {labels biases periods minima : ℝ → ℝ} {traces : ℝ → Set Plane}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def Winner (route : Route fast slow fold height) (laps : Plane → Lap)
    (threshold depth eps duration bias : ℝ) (trace : Set Plane) (time : ℝ) :=
  time < duration ∨ time = duration ∧ ∃ label, LongestLabel route laps threshold depth eps label ∧
    Represents route laps (cubeRoot eps) label bias trace time ∧
    BiasPeak fast slow eps bias trace time (mark fold height (cubeRoot eps) label)

structure Competition (route : Route fast slow fold height) (laps : Plane → Lap)
    (lower upper threshold depth : ℝ) (labels biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane) : Prop extends
    CrossingFamily (𝓝[>] 0) fast slow fold height lower upper id labels biases periods minima traces where
  selected : ∀ᶠ eps in 𝓝[>] 0, LongestLabel route laps threshold depth eps (labels eps) ∧
    Represents route laps (cubeRoot eps) (labels eps) (biases eps) (traces eps) (periods eps)
  expansion : (fun eps => periods eps - periodModel fast slow fold height (cubeRoot eps)) =O[𝓝[>] 0] (fun _ => (1 : ℝ))
  compares : ∀ᶠ sample in nearby fast slow fold height lower upper,
    Winner route laps threshold depth sample.eps (periods sample.eps) sample.bias sample.trace sample.duration

theorem competition (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ (route : Route fast slow fold height) (laps : Plane → Lap) (threshold depth size cost : ℝ)
      (labels biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane),
      Atlas route laps ∧ CriticalWindow route laps lower upper order threshold depth size cost ∧
      Competition route laps lower upper threshold depth labels biases periods minima traces := by
  obtain ⟨route, laps, threshold, depth, size, cost, recog, window, boundary, pos, covers⟩ := deep_periods inputs
  obtain ⟨labels, longest⟩ := window.choose_maximum
  let periods := fun eps => route.periodAt laps (cubeRoot eps) (labels eps)
  have family := window.family (eps := id) (labels := labels) tendsto_id (longest.mono fun _ best => best.1)
    (longest.mono fun _ best => best.local_max.deriv_eq_zero) recog.atlas inputs
  have expansion : (fun eps => periods eps - periodModel fast slow fold height (cubeRoot eps)) =O[𝓝[>] 0]
      (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound cost ?_
    filter_upwards [longest, window.works] with eps best ready
    simpa only [Real.norm_eq_abs, abs_one, mul_one] using (ready _ best.1).2.2.2 best.local_max.deriv_eq_zero
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, recog.atlas, window, family,
    longest.mono fun _ best => ⟨best, rfl, rfl, rfl⟩, expansion, ?_⟩
  have near := nearby_cluster inputs.shape inputs.bias
  have all := shallow_loses inputs.shape inputs.bias inputs.units pos expansion
  filter_upwards [covers, all, near.small.eventually longest, near.small.eventually (window.maximum_peaks inputs)]
    with sample covered deep best peaks
  rcases lt_or_ge sample.duration (periods sample.eps) with short | long
  · exact Or.inl short
  obtain ⟨label, big, hit⟩ := deep long
  obtain ⟨inside, rep⟩ := covered label big hit
  have upper : sample.duration ≤ periods sample.eps := rep.2.2.symm.trans_le (best.2 inside)
  have winner : LongestLabel route laps threshold depth sample.eps label :=
    ⟨inside, fun _ mem => (best.2 mem).trans (long.trans_eq rep.2.2.symm)⟩
  refine Or.inr ⟨le_antisymm upper long, label, winner, rep, ?_⟩
  rw [← rep.1, ← rep.2.1, ← rep.2.2]
  exact peaks _ winner

theorem CrossingFamily.separation_limit (family : CrossingFamily (𝓝[>] 0) fast slow fold height lower upper
    id labels biases periods minima traces) :
    Tendsto (fun eps => separation fast fold height (biases eps) (traces eps)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [separation, abs_zero, max_self] using family.bias.abs.max family.planar

namespace Competition
variable (data : Competition route laps lower upper threshold depth labels biases periods minima traces)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include data shape control

theorem within : ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
    separation fast fold height (biases eps) (traces eps) < radius ∧
    ∀ bias ∈ Icc lower upper, ∀ trace time, Cycle (field fast slow eps bias) trace time →
      separation fast fold height bias trace < radius → Winner route laps threshold depth eps (periods eps) bias trace time := by
  obtain ⟨radius, pos, ready⟩ := fixed_neighborhood (property := fun eps => Winner route laps threshold depth eps
    (periods eps)) shape control data.compares
  exact ⟨radius, pos, (data.separation_limit.eventually_lt_const pos).and ready⟩

theorem global (gaps : Gaps fast slow fold height lower) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace time, Cycle (field fast slow eps bias) trace time →
      Winner route laps threshold depth eps (periods eps) bias trace time := by
  have wins := localizes (property := fun eps => Winner route laps threshold depth eps (periods eps))
    shape control gaps (periods := periods) data.leading data.compares
  filter_upwards [wins] with eps best bias member trace time cycle
  exact (lt_or_ge time (periods eps)).elim Or.inl (best bias member trace time cycle)

end Competition
end LongestPeriod.Passage
