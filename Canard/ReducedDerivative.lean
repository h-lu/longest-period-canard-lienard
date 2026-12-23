module

public import Canard.JetGain

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

variable {fast slow core tail safe : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

theorem gain_algebra {width root pulse : ℝ} (positive : 0 < width) (large : 0 < root) (good : 0 < pulse)
    (period approach main correction initial last first : ℝ)
    (split : approach / (2 * root) = main + correction + width * pulse * last / (2 * root) -
      width * initial * first / (2 * root)) :
    period / (2 * root) = pulse / (2 * width * root) *
      ((period + approach) * width ^ 3 / (width ^ 2 * pulse) - width ^ 2 * last +
       width ^ 2 * (initial / pulse) * first) - main - correction := by
  have eq : pulse / (2 * width * root) *
      ((period + approach) * width ^ 3 / (width ^ 2 * pulse) - width ^ 2 * last +
       width ^ 2 * (initial / pulse) * first) =
      period / (2 * root) + approach / (2 * root) - width * pulse * last / (2 * root) +
      width * initial * first / (2 * root) := by field_simp
  rw [eq, split]
  ring

namespace Assembled
variable (atlas : Atlas route laps) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (jet : DensityJet fast slow fold height order coeff core tail safe)
include atlas shape control jet

theorem response_split : ∀ᶠ data in escaping,
    route.approachResponse laps data / (2 * √(2 * data.2)) =
      depthAt data ^ order * route.jetOdd laps core tail safe order data + data.1 ^ 3 * route.jetChord laps core safe data +
        data.1 * route.transmission laps data * edgeSample fast slow core safe fold height laps data 0 / (2 * √(2 * data.2)) -
        data.1 * route.firstPulse laps data * edgeSample fast slow core safe fold height laps data (-(route.eta / data.1 ^ 2)) /
          (2 * √(2 * data.2)) := by
  have enter := atlas.passage.entrance
  filter_upwards [enter.solutions, enter.boxes, enter.escape.interior, jet.eventual_range shape enter]
    with data arc box valid ready
  have result := jet.exact_variation shape control arc box valid ready
  unfold Route.approachResponse
  dsimp only
  rw [result, sub_div, add_div, add_div, odd_scaling _ _ _ _ _ _ _ _ _ _ _ _ valid.1, mul_div_assoc (data.1 ^ 3)]
  rfl

theorem reduced_derivative : ∀ᶠ data in escaping,
    deriv (route.periodAt laps data.1) data.2 / (2 * √(2 * data.2)) =
      route.bare laps data * route.jetGain laps core safe data - depthAt data ^ order *
        route.jetOdd laps core tail safe order data - data.1 ^ 3 * route.jetChord laps core safe data := by
  filter_upwards [atlas.response_split shape control jet, atlas.scale.positive, atlas.scale.recedes.eventually_gt_atTop 0,
    atlas.transmitted_pos shape control] with data split positive big good
  exact gain_algebra positive (by positivity : 0 < √(2 * data.2)) good _ _ _ _ _ _ _ split

end Assembled
end LongestPeriod.Passage
