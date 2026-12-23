module

public import Canard.TransmissionRemainder

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

namespace Assembled
variable (built : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold) (scale : Scale along deltas bases)
include built shape control units scale

theorem factor_remainder (short : Tendsto (fun idx => deltas idx * bases idx ^ 2) along (𝓝 0)) :
    (fun idx => Real.log (route.bare laps (deltas idx, bases idx)) + action (bases idx) - logWidth (deltas idx))
      =O[along] (fun _ => (1 : ℝ)) := by
  have chosen := built.reindex scale
  obtain ⟨size, limits⟩ := chosen.gauge shape control units
  refine IsBigO.of_bound (220 * size + 72 * size * √route.eta + 190 + |Real.log (2 * √2)|) ?_
  filter_upwards [limits, scale.recedes.eventually_ge_atTop 1, chosen.passage.entrance.escape.room,
    scale.toward.eventually (built.factor_log shape control), short.eventually_le_const zero_lt_one]
    with idx test big room identity tiny
  have inside : bases idx < route.eta / deltas idx ^ 2 := by linarith
  have pos := zero_lt_one.trans_le big
  have approx := test.log_remainder shape control big inside
  change |Real.log (route.transmission laps (deltas idx, bases idx)) + action (bases idx) - Real.log √(bases idx)| ≤ _
    at approx
  change Real.log (route.bare laps (deltas idx, bases idx)) = Real.log (route.transmission laps (deltas idx, bases idx)) +
    logWidth (deltas idx) - Real.log (2 * √(2 * bases idx)) at identity
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, Real.log_mul (by positivity) (by positivity)] at identity
  rw [Real.norm_eq_abs, norm_one, mul_one, identity]
  have cost := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 220) test.size_pos.le) tiny
  have extra := abs_le.mp (le_refl |Real.log (2 * √2)|)
  exact abs_le.mpr (by constructor <;> linarith only [cost, extra, abs_le.mp approx])

omit shape control units in
theorem critical_powers (localData : LocalData fast slow fold height lower upper 0 coeff)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) (order : ℕ) :
    Tendsto (fun idx => deltas idx * bases idx ^ order) along (𝓝 0) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have pos := div_pos localData.positive (returnGain_pos localData.shape localData.bias localData.units basis)
  have balance := built.critical_factor localData basis scale critical
  exact scale.logarithmic_powers (built.factor_scale localData.shape localData.bias localData.units scale pos balance) order

omit shape control units in
theorem critical_action (localData : LocalData fast slow fold height lower upper 0 coeff)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    (fun idx => action (bases idx) - logWidth (deltas idx)) =O[along] (fun _ => (1 : ℝ)) := by
  obtain ⟨basis⟩ := Airy.basis_exists
  have pos := div_pos localData.positive (returnGain_pos localData.shape localData.bias localData.units basis)
  have balance := built.critical_factor localData basis scale critical
  have approx := built.factor_remainder localData.shape localData.bias localData.units scale
    (built.critical_powers scale localData critical 2)
  exact (approx.sub ((balance.log pos.ne').isBigO_one ℝ)).congr (fun idx => by ring) (fun _ => rfl)

end Assembled
end LongestPeriod.Passage
