module

public import Canard.PhaseCharge

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace LongestPeriod.Competitor

structure Angular (fast : ℝ → ℝ) (eps center duration mass cost : ℝ) (path : ℝ → Plane) : Prop where
  positive : 0 < eps
  lower : 0 < mass
  upper : 0 < cost
  rate : ∀ time ∈ Icc 0 duration, velocity fast path time ≠ 0 →
    eps * mass ≤ √eps * deriv (phase fast eps center path) time + cost * |velocity fast path time|

def stripCost (limit mass width amount : ℝ) :=
  max (limit / width) (phaseRatio limit mass * limit / amount ^ 2)

variable {fast slow : ℝ → ℝ} {fold height lower upper edge size slope limit eps bias center low high mass cost width
  inner duration peak west east amount time : ℝ} {path : ℝ → Plane}

theorem strip_cost_pos (large : 0 < limit) (wide : 0 < width) (mass amount : ℝ) :
    0 < stripCost limit mass width amount := (div_pos large wide).trans_le (le_max_left _ _)

theorem Turns.charge (turns : Turns fast slow eps bias center duration peak west east path)
    (cage : Cage fast slow eps bias center size low high path) (shape : H1 fast fold height)
    (stiff : Stiffness fast edge size slope limit) (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper)
    (window : SpeedWindow size high edge slope limit (equilibrium slow lower) (phaseRatio limit mass) width inner)
    (negative : altitude path 0 < 0) (positive : 0 < mass) (here : time ∈ Icc 0 duration)
    (regular : velocity fast path time ≠ 0) :
    phaseCharge eps center (displacement center path time) (velocity fast path time) limit mass
      (stripCost limit mass (min width inner) (min (slope / 4) (slope * width / 2))) := by
  have wide := lt_min window.reach.wide window.back.wide
  rcases le_total (phaseRatio limit mass * center ^ 2) eps with small | big
  · exact charge_small turns.positive positive (strip_cost_pos stiff.upper wide _ _).le regular small
  rcases le_total (min width inner * |center|) |displacement center path time| with far | near
  · exact charge_outer turns.positive positive stiff.upper regular wide (le_max_left _ _) far
  have pos := lt_min window.reach.positive window.back.positive
  have fastEnough := turns.central_speed cage shape stiff control member window negative big here near
  exact charge_inner turns.positive positive stiff.upper regular pos (le_max_right _ _) big
    (near.trans (mul_le_of_le_one_left (abs_nonneg _) ((min_le_left _ _).trans window.reach.small))) fastEnough

theorem angular_uniform (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ mass > 0, ∃ cost > 0, ∀ᶠ eps in 𝓝[>] 0, ∀ bias ∈ Icc lower upper, ∀ center duration peak west east path,
      Turns fast slow eps bias center duration peak west east path → Angular fast eps center duration mass cost path := by
  obtain ⟨size, big, low, positive, high, large, all⟩ := uniform_estimates shape control
  obtain ⟨edge, gap, slope, limit, stiff⟩ := stiffness_exists shape control big
  let mass := min 1 low / 2
  have nonneg : 0 < mass := div_pos (lt_min zero_lt_one positive) (by norm_num)
  have rate : 0 < phaseRatio limit mass := pow_pos (div_pos stiff.upper nonneg) _
  obtain ⟨width, inner, window⟩ := speed_window stiff gap large rate
  let cost := stripCost limit mass (min width inner) (min (slope / 4) (slope * width / 2))
  have costPos : 0 < limit + cost := add_pos stiff.upper (strip_cost_pos stiff.upper (lt_min window.reach.wide window.back.wide) _ _)
  refine ⟨mass, nonneg, limit + cost, costPos, ?_⟩
  filter_upwards [all] with eps ready
  intro bias member center duration peak west east path turns
  obtain ⟨cage, estimates⟩ := ready bias member _ _ _ _ _ _ turns
  refine ⟨turns.positive, nonneg, costPos, ?_⟩
  intro time mem regular
  rw [phase_rate shape turns.positive turns.root turns.sol regular]
  have le : 2 * mass ≤ low := by unfold mass; linarith [min_le_right (1 : ℝ) low]
  refine angular_payment turns.positive stiff.upper regular (by unfold mass; linarith [min_le_left (1 : ℝ) low])
    (le.trans (cage.chord _ (cage.stay time).1).1) ?_
    (turns.charge cage shape stiff control member window estimates.base.2 nonneg mem regular)
  apply (stiff.gentle _ (cage.stay time).1).trans
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)) stiff.upper.le

end LongestPeriod.Competitor
