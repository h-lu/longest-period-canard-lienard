module

public import Canard.LossScale

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage

def Lap.exitWeight (lap : Lap) (slow weight : ℝ → ℝ) (fold delta : ℝ) :=
  ∫ level in (0 : ℝ)..lap.stop, integrand slow weight fold delta lap.bias lap.foldPath level

def Lap.exitChange (lap : Lap) (fast slow weight : ℝ → ℝ) (fold height delta : ℝ) :=
  lap.exitWeight slow weight fold delta - weighted slow weight 0 (right fast height) * lap.stop

variable {fast slow weight : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {family : Index → Lap} {laps : Plane → Lap}

theorem Lap.exit_one (lap : Lap) (slow : ℝ → ℝ) (fold delta : ℝ) :
    lap.exitWeight slow (fun _ => 1) fold delta = elapsed slow fold delta lap.bias lap.foldPath 0 lap.stop := by
  simp only [exitWeight, integrand, weighted, one_mul, density, elapsed, speed, inner]

theorem weighted_one (slow : ℝ → ℝ) (bias : ℝ) : weighted slow (fun _ => 1) bias = density slow bias := by
  funext pos
  simp [weighted]

theorem price_return (slow weight : ℝ → ℝ) (pos : ℝ) :
    Branch.integrand slow weight 0 pos = -weighted slow weight 0 pos := by
  simp [Branch.integrand, weighted, density, div_eq_mul_inv]

theorem scale_quotient {values factors : Index → ℝ} (approx : values =O[along] factors)
    (positive : ∀ᶠ idx in along, 0 < factors idx) :
    (fun idx => values idx / factors idx) =O[along] (fun _ => (1 : ℝ)) := by
  obtain ⟨bound, estimate⟩ := approx.bound
  refine IsBigO.of_bound bound ?_
  filter_upwards [estimate, positive] with idx small pos
  rw [norm_one, mul_one, norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr pos.ne')).mpr small

namespace Assembled
variable (built : Assembled along deltas bases route family) (shape : H1 fast fold height)
  (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
include built shape control units

theorem reduced_cost (reg : ContDiff ℝ ∞ weight) :
    (fun idx => route.slowCost weight (deltas idx) (family idx) - weightedTime fast slow weight fold height +
      weightedLoss fast slow weight fold height (height - deltas idx ^ 2 * bases idx) -
      deltas idx ^ 2 * (family idx).exitChange fast slow weight fold height (deltas idx) +
      deltas idx ^ 3 * deriv (weighted slow weight 0) fold * logWidth (deltas idx)) =O[along]
        (fun idx => deltas idx ^ 3) := by
  have extra := built.regular_expansion shape control units (reg.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞)))
  have main := built.approach_cost shape control units reg
  have enter := built.passage.entrance
  have leave := built.passage.departure
  have cont : Continuous (fun pos => weight pos * clockRate fast slow pos) :=
    reg.continuous.mul (clock_continuous shape control)
  rw [weightedTime_eq shape control reg.continuous, ← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable fold (middle fast fold (height - route.eta))) (cont.intervalIntegrable _ (right fast height))]
  refine (extra.add main).congr' ?_ EventuallyEq.rfl
  filter_upwards [enter.solutions, enter.boxes, leave.solutions, leave.boxes] with idx arc strip exit out
  dsimp only [Pi.add_apply, Route.foldCost, Lap.exitChange, Lap.exitWeight]
  rw [cost_add arc exit strip out control reg.continuous, price_return]
  unfold cost
  ring

theorem reduced_period :
    (fun idx => route.period (deltas idx) (family idx) - slowTime fast slow fold height / deltas idx ^ 3 +
      loss fast slow fold height (height - deltas idx ^ 2 * bases idx) / deltas idx ^ 3 -
      (family idx).exitChange fast slow (fun _ => 1) fold height (deltas idx) / deltas idx +
      deriv (density slow 0) fold * logWidth (deltas idx)) =O[along] (fun _ => (1 : ℝ)) := by
  have approx := built.reduced_cost shape control units (contDiff_const (c := (1 : ℝ)))
  simp only [weightedTime, one_mul, loss_one, weighted_one] at approx
  obtain ⟨bound, estimate⟩ := approx.bound
  refine IsBigO.of_bound bound ?_
  filter_upwards [built.scale.positive, estimate] with idx pos small
  have positive := pow_pos pos 3
  rw [route.slowCost_one _ pos, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos positive] at small
  rw [norm_one, mul_one, Real.norm_eq_abs]
  apply le_of_mul_le_mul_right _ positive
  rw [← abs_of_pos positive, ← abs_mul, abs_of_pos positive]
  refine le_trans (le_of_eq ?_) small
  unfold slowTime
  congr 1
  field_simp

omit shape control units in
theorem higher_reduction (localData : LocalData fast slow fold height lower upper order coeff)
    (higher : order ≠ 0)
    (depths : Tendsto (fun idx => (deltas idx ^ 2 * bases idx) ^ order * depthPower (bases idx)) along (𝓝 0)) :
    (fun idx => route.period (deltas idx) (family idx) - slowTime fast slow fold height / deltas idx ^ 3 -
      (family idx).exitChange fast slow (fun _ => 1) fold height (deltas idx) / deltas idx) =O[along]
      (fun _ => (1 : ℝ)) := by
  have approx := built.reduced_period localData.shape localData.bias localData.units
  simp only [localData.finite.deriv_eq localData.shape localData.bias, ite_eq_right higher, zero_mul, add_zero] at approx
  have small := (built.finite_loss localData.shape localData.finite depths).tendsto_div_nhds_zero
  exact (approx.sub (small.isBigO_one ℝ)).congr (fun _ => by ring) (fun _ => rfl)

omit built shape control units in
theorem critical_reduction (atlas : Atlas route laps) (scale : Scale along deltas bases)
    (localData : LocalData fast slow fold height lower upper 0 coeff)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    (fun idx => route.period (deltas idx) (laps (deltas idx, bases idx)) -
      slowTime fast slow fold height / deltas idx ^ 3 -
      (laps (deltas idx, bases idx)).exitChange fast slow (fun _ => 1) fold height (deltas idx) / deltas idx +
      3 * deriv (density slow 0) fold * logWidth (deltas idx)) =O[along] (fun _ => (1 : ℝ)) := by
  have approx := (atlas.reindex scale).reduced_period localData.shape localData.bias localData.units
  have lossRate := atlas.critical_loss scale localData (contDiff_const (c := (1 : ℝ))) critical
  simp only [loss_one, weighted_one] at lossRate
  have small := scale_quotient lossRate (scale.positive.mono fun _ pos => pow_pos pos 3)
  refine (approx.sub small).congr' ?_ EventuallyEq.rfl
  filter_upwards [scale.positive] with idx pos
  field_simp
  ring

end Assembled
end LongestPeriod.Passage
