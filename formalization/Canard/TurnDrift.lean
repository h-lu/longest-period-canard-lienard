module

public import Canard.TurnControl

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open BentProbe

def signedStep (order : ℕ) (test : Probe) := test.2 * test.1.1 ^ order

def TurnDrift {fast slow : ℝ → ℝ} {fold height : ℝ} (route : Route fast slow fold height)
    (laps : Plane → Lap) (order : ℕ) (read : Plane → ℝ) (sign gain : ℝ) :=
  Drift (atTurns route laps) (signedStep order) (read ∘ Prod.fst) (read ∘ shift sign) gain

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff sign gain point : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap} {order : ℕ} {read : Plane → ℝ}
  {values : ℝ → ℝ → ℝ}

theorem TurnDrift.bound (limit : TurnDrift route laps order read sign gain) :
    ∀ᶠ test in atTurns route laps, |read (shift sign test) - read test.1| ≤ (|gain| + 1) * stride order test := by
  have bound := (Drift.abs limit).eventually_le_const (lt_add_one _)
  filter_upwards [turn_pos, stride_pos order, bound] with test pos good estimate
  rw [signedStep, abs_mul, abs_of_pos (pow_pos pos order)] at estimate
  exact (div_le_iff₀ good).mp estimate

theorem TurnDrift.neg (limit : TurnDrift route laps order read sign gain) :
    TurnDrift route laps order (fun data => -read data) sign (-gain) := Drift.neg limit

theorem TurnDrift.const (route : Route fast slow fold height) (laps : Plane → Lap) (order : ℕ)
    (value : ℝ → ℝ) (sign : ℝ) : TurnDrift route laps order (fun data => value data.1) sign 0 :=
  Drift.const _ _ _

theorem TurnControl.real (drift : ∀ sign, |sign| = 1 → ∃ gain, TurnDrift route laps order read sign gain)
    (small : TinyTurn route laps order (alongLap read)) : TurnControl route laps order read := by
  obtain ⟨left, first⟩ := drift 1 abs_one
  obtain ⟨right, last⟩ := drift (-1) (by norm_num)
  refine ⟨⟨max (|left| + 1) (|right| + 1), by positivity, ?_⟩, small.abs.congr ?_⟩
  · filter_upwards [first.bound, last.bound, stride_pos order] with test low high pos
    apply Stencil.centered_close
    · rw [Real.dist_eq]
      exact low.trans (mul_le_mul_of_nonneg_right (le_max_left ..) pos.le)
    rw [Real.dist_eq]
    exact high.trans (mul_le_mul_of_nonneg_right (le_max_right ..) pos.le)
  · exact Eventually.of_forall fun test => by simp only [Real.norm_eq_abs, turnSample_eq]

theorem ScaledResponse.turn {scale : Plane → ℝ} {weight : ℝ}
    (response : ScaledResponse scale values point gain) (pos : ∀ᶠ data in escaping, 0 < scale data)
    (ratio : Tendsto (fun data => scale data / √(2 * data.2) / data.1 ^ order)
      (stationaryFilter route laps) (𝓝 weight)) (sign : ℝ) :
    TurnDrift route laps order (fun data => values data.1 data.2) sign (gain * weight * sign) := by
  apply (drift_iff (values := fun data => values data.1) (scale := fun data => data.1 ^ order) sign
    (response.regular.filter_mono stationary_finer)).mpr
  apply (((response.real.mono_left stationary_finer).mul ratio).mul_const sign).congr'
  filter_upwards [pos.filter_mono stationary_finer] with data positive
  rw [← mul_div_assoc, ← mul_div_assoc, div_mul_cancel₀ _ positive.ne']
  ring

namespace Assembled
variable (built : Atlas route laps) (localData : LocalData fast slow fold height lower upper 0 coeff)
  (basis : Airy.Basis)
include built localData

theorem turn_bias_control (lt : order < 30) : TurnControl route laps order (fun data => (laps data).bias) :=
  TurnControl.real (fun sign _ => ⟨0, built.turn_bias localData.shape localData.bias localData.units sign order⟩)
    (TinyTurn.bias lt)

include basis

theorem turn_scale : Tendsto (fun data => route.transmission laps data / √(2 * data.2) / data.1 ^ 1)
    (stationaryFilter route laps) (𝓝 (2 * (coeff / returnGain fast slow fold height basis))) := by
  apply ((built.critical_response localData basis).const_mul 2).congr
  intro data
  simp only [Route.bare, Route.transmission, onBranch, bareFactor]
  ring

theorem turn_out_scale : Tendsto (fun data => route.outScale laps data / √(2 * data.2) / data.1 ^ 3)
    (stationaryFilter route laps) (𝓝 (2 * (coeff / returnGain fast slow fold height basis))) := by
  apply (built.turn_scale localData basis).congr'
  filter_upwards [built.scale.positive.filter_mono stationary_finer] with data pos
  rw [Route.outScale, physicalScale, pow_one]
  field_simp

theorem initial_turn (sign : ℝ) : TurnDrift route laps 1 (fun data => (laps data).foldPath 0) sign
    (-1 * (2 * (coeff / returnGain fast slow fold height basis)) * sign) :=
  (built.initial_response localData.shape localData.bias localData.units).turn
    (built.transmitted_pos localData.shape localData.bias) (built.turn_scale localData basis) sign

theorem port_turn (sign : ℝ) : TurnDrift route laps 3 (fun data => route.portAt laps data.1 data.2) sign
    (airyGain basis * (2 * (coeff / returnGain fast slow fold height basis)) * sign) :=
  (built.jump_response localData.shape localData.bias localData.units basis).1.turn
    (built.outScale_pos localData.shape localData.bias) (built.turn_out_scale localData basis) sign

end Assembled
end LongestPeriod.Passage
