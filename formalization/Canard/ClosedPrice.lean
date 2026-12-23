module

public import Canard.AnchoredIntegral

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace LongestPeriod.Passage

variable {fast slow biases : ℝ → ℝ} {fold height lower upper delta eta cap base size coeff : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem price_integral (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (test : SampleControl slow fold height eta (priceAt slow) size)
    (near : ∀ᶠ bias in 𝓝 (biases base), StripData fast slow fold eta delta bias cap)
    (valid : base ∈ Ioo 0 cap) (reg : DifferentiableAt ℝ biases base) :
    DifferentiableAt ℝ (fun label => entranceCost fast slow fold delta (biases label) cap label) base := by
  let reading := shotPrice fast slow fold delta cap biases
  have strip := near.self_of_nhds
  have inside := Ioo_mem_nhds valid.1 valid.2
  have domain := uIcc_of_le (neg_nonpos.mpr strip.box.nonneg)
  have current := reg.continuousAt.tendsto.eventually near
  have continuous : ∀ᶠ label in 𝓝 base, ContinuousOn (reading label) (uIcc (-cap) 0) := by
    rw [domain]
    filter_upwards [inside, current] with label here data
    exact test.regular data (shot_spec shape control data.box (Ioo_subset_Icc_self here))
  have smooth : ∀ level ∈ uIcc (-cap) 0, DifferentiableAt ℝ (fun label => reading label level) base := by
    rw [domain]
    exact fun _ mem => price_differentiable shape control near valid reg mem
  obtain ⟨constant, shifts⟩ := reg.isBigO_sub.bound
  obtain ⟨large, fixed⟩ := ((strip.box.price_weight control).family strip.box shape control).change_bound
  have estimate : ∀ᶠ label in 𝓝 base, ∀ level ∈ uIcc (-cap) 0,
      |reading label level - reading base level| ≤ (size * constant + large) * |label - base| := by
    rw [domain]
    filter_upwards [inside, current, shifts] with label here data change
    intro level mem
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at change
    have arc := shot_spec shape control data.box (Ioo_subset_Icc_self here)
    have next := shot_spec shape control strip.box (Ioo_subset_Icc_self here)
    have one := (test.point_change data arc strip next shape control mem).trans
      (mul_le_mul_of_nonneg_left change test.nonneg)
    rw [← mul_assoc] at one
    have two := fixed label here base valid level mem
    rw [add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add one two)
  have diff := parameter_integral continuous smooth estimate
  simp only [entranceCost, cost, integrand, weighted, one_mul]
  exact diff.differentiableAt.const_mul (delta ^ 2)

namespace Assembled
variable (built : Atlas route laps)
include built

theorem price_derivative (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) : BranchDerivative laps route.eta (entranceCost fast slow fold) := by
  obtain ⟨large, test⟩ := (priceAt_smooth control).control shape control route.eta
  have enter := built.passage.entrance
  have size := mul_nonneg enter.inside.1.le test.nonneg
  refine built.freeze shape control units size ?_ ?_
  · filter_upwards [built.near_strips shape control units, enter.solutions, enter.escape.interior,
      built.projection shape control units] with data near arc valid projected
    have diff := projected.derivative.1.differentiableAt (by simp)
    exact ⟨price_integral shape control test near valid diff,
      (arc.cost_diff near.self_of_nhds.box shape control valid).differentiableAt⟩
  · intro width bias target depth label strip second short valid
    have mem := Ioo_subset_Icc_self valid
    have estimate := strip.price_change (shot_spec shape control strip.box mem) shape control valid second
      (shot_spec shape control second.box mem) test
    refine estimate.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact (le_div_iff₀ (pow_pos strip.pos 3)).mpr (mul_le_of_le_one_right size (pow_le_one₀ strip.pos.le short))

theorem closed_density_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    Tendsto (fun data : Plane => deriv (onBranch laps route.eta (entranceCost fast slow fold) data.1) data.2 /
      (data.1 ^ 3 * (2 * √(2 * data.2)))) escaping (𝓝 (-deriv (density slow 0) fold)) := by
  have result := built.price_derivative shape control units
  have grows := Real.tendsto_sqrt_atTop.comp (built.scale.recedes.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have small := (result.flat.scaled 1).div_atTop (grows.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have fixed := built.passage.entrance.density_cost_limit shape control units
  have combined := small.add fixed
  rw [zero_add] at combined
  exact combined.congr fun data => by
    simp only [Function.comp_apply, pow_one, atFixed, biasAt]
    rw [div_div, sub_div, sub_add_cancel]

theorem closed_price_limit (localData : LocalData fast slow fold height lower upper 0 coeff) :
    Tendsto (fun data : Plane => deriv (onBranch laps route.eta (entranceCost fast slow fold) data.1) data.2 /
      (data.1 ^ 3 * (2 * √(2 * data.2)))) escaping (𝓝 (-coeff)) := by
  simpa only [localData.finite.deriv_eq localData.shape localData.bias, ite_true] using
    built.closed_density_limit localData.shape localData.bias localData.units

end Assembled
end LongestPeriod.Passage
