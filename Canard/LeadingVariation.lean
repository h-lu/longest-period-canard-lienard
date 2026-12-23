module

public import Canard.FoldCurvature

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff : ℝ}

namespace Passage

def densityRate (slow : ℝ → ℝ) (fold delta bias : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  deriv (density slow bias) (fold + delta * path level)

variable {Index : Type*} {along : Filter Index} {eta : ℝ} {deltas biases caps bases : Index → ℝ}
  {paths : Index → ℝ → ℝ}

namespace Entrance
variable (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
include entrance

theorem density_average (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    Tendsto (fun idx => responseIntegral fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx)
      (densityRate slow fold (deltas idx) (biases idx) (paths idx)) (-(caps idx)) 0 / (2 * √(2 * bases idx)))
      along (𝓝 (deriv (density slow 0) fold)) :=
  entrance.average shape control units (entrance.physical_test shape control units (price_regular control))

theorem leading_average (localData : LocalData fast slow fold height lower upper 0 coeff) :
    Tendsto (fun idx => responseIntegral fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx)
      (densityRate slow fold (deltas idx) (biases idx) (paths idx)) (-(caps idx)) 0 / (2 * √(2 * bases idx)))
      along (𝓝 coeff) := by
  simpa only [localData.finite.deriv_eq localData.shape localData.bias, ite_true]
    using entrance.density_average localData.shape localData.bias localData.units

theorem curvature_average (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    Tendsto (fun idx => responseIntegral fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx)
      (slopeBend fast slow fold (deltas idx) (biases idx) (paths idx)) (-(bases idx)) 0 / √(2 * bases idx))
      along (𝓝 1) := by
  have test := entrance.physical_test shape control units (curvature_regular shape control)
  have result := (entrance.half_averages shape control units test).2.div_const (√2)
  rw [curvature_fold shape control units, one_mul, div_self (by positivity : √(2 : ℝ) ≠ 0)] at result
  refine result.congr' ?_
  filter_upwards [entrance.escape.positive] with idx pos
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_div, mul_comm (√(bases idx)),
    show slopeBend fast slow fold (deltas idx) (biases idx) (paths idx) = _ from
      funext (slopeBend_eq shape pos slow (paths idx) (biases idx))]

end Entrance
end Passage
end LongestPeriod
