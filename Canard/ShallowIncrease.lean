module

public import Canard.ShallowPayment

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Competitor
open Passage Varying

variable {fast slow : ℝ → ℝ} {fold height lower upper size price boundary : ℝ}
  {route : Route fast slow fold height} {charts : Sample → Outlet.ChartData}

theorem rest_split (route : Route fast slow fold height) (charts : Sample → Outlet.ChartData) (sample : Sample)
    (positive : 0 < sample.delta) :
    (fun level => rest route charts (sample, level)) = (fun level => sample.delta ^ 3 *
        (charts sample).duration route sample.delta level - (charts sample).cost route level) := by
  funext level
  have pos := pow_pos positive 3
  unfold rest middleCost before after Branch.Sample.pay jumpCost width details setting
    Outlet.ChartData.duration Outlet.durationAt Outlet.travel Outlet.ChartData.cost
  simp only [Outlet.ChartData.atLevel, Outlet.track, Branch.outerTime, Central.time_eq, Jump.integral_time,
    mul_add, ← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul, Branch.integral_time _ _ _ _ _ pos,
    mul_div_cancel₀ _ pos.ne']
  ring

namespace Catalog
variable (family : Catalog route lower upper boundary size price charts)
include family

theorem rest_derivative : Tendsto (fun sample => deriv (fun value => rest route charts (sample, value))
    (outlet route sample)) (shallow fast slow fold height lower upper boundary)
    (𝓝 (1 / slow (LongestPeriod.right fast height))) := by
  refine (Varying.response_iff ?_).mp family.rest_drift
  filter_upwards [family.covers, family.fold_price] with sample record prices
  rw [rest_split route charts sample record.valid.delta_pos]
  have time := (Outlet.Solved.periods record.solved family.shape family.control).self_of_nhds
  exact ((time.differentiableAt (by simp)).const_mul _).sub prices.1

theorem increasing : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
    0 < deriv ((charts sample).duration route sample.delta) (outlet route sample) := by
  have pos := (family.control.sign family.control.zero_in family.control.zero _).2 family.shape.right_pos
  have late := family.rest_derivative.eventually_const_lt (one_div_pos.mpr pos)
  filter_upwards [family.covers, family.fold_price, late] with sample record prices growth
  have time := (Outlet.Solved.periods record.solved family.shape family.control).self_of_nhds
  have diff := (time.differentiableAt (by simp)).hasDerivAt
  rw [rest_split route charts sample record.valid.delta_pos,
    ((diff.const_mul (sample.delta ^ 3)).fun_sub prices.1.hasDerivAt).deriv] at growth
  apply pos_of_mul_pos_right _ (pow_pos record.valid.delta_pos 3).le
  exact lt_trans (by norm_num : (0 : ℝ) < 1/8) (prices.2.trans (sub_pos.mp growth))

end Catalog
end LongestPeriod.Competitor
