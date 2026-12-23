module

public import Canard.Stability
public import Canard.ExitWeight
public import Canard.FoldBalance

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {deltas bases eps : Index → ℝ} {route : Route fast slow fold height} {laps : Index → Lap}

theorem Assembled.strict_gain (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ᶠ idx in along, weightedTime fast slow (deriv fast) fold height <
      route.slowCost (deriv fast) (deltas idx) (laps idx) := by
  have regular : ContDiff ℝ 1 (deriv fast) := (contDiff_infty_iff_deriv.mp shape.smooth).2.of_le (by simp)
  have cont : Continuous (fun pos => deriv fast pos * clockRate fast slow pos) :=
    regular.continuous.mul (clock_continuous shape control)
  obtain ⟨size, remainder⟩ := (built.regular_expansion shape control units regular).bound
  obtain ⟨error, lowerBound⟩ := built.passage.entrance.balance shape control
    (scale := route.scale) (built.runs.mono fun _ run => run.tiny.le)
  let coeff := Branch.integrand slow (deriv fast) 0 (right fast height)
  have positive : 0 < coeff := div_pos (shape.right_sign shape.right_pos)
    (sub_pos.mpr ((control.sign control.zero_in control.zero _).2 shape.right_pos))
  have main := (built.passage.stop_limit shape control units).mul_const coeff
  have exit := built.passage.weighted_exit shape control units regular.continuous
  rw [(shape.stationary fold).mpr (Or.inl rfl), mul_zero] at exit
  have gain := (main.add exit).sub (built.scale.small.const_mul (size + error))
  rw [add_zero, mul_zero, sub_zero] at gain
  filter_upwards [gain.eventually_const_lt (mul_pos airy_pole.positive positive), remainder, lowerBound,
    built.scale.positive, built.passage.entrance.solutions, built.passage.departure.solutions,
    built.passage.entrance.boxes, built.passage.departure.boxes] with idx good bound early pos crossing out box endBox
  have split := cost_add crossing out box endBox control regular.continuous
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos pos 3), Route.foldCost, split] at bound
  unfold cost at bound early
  rw [weightedTime_eq shape control regular.continuous,
    ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable fold
      (middle fast fold (height - route.eta))) (cont.intervalIntegrable _ (right fast height))]
  unfold coeff at good
  linarith only [(abs_le.mp bound).1, early, mul_pos (pow_pos pos 2) good]

theorem Assembled.attracting (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (nonneg : 0 ≤ weightedTime fast slow (deriv fast) fold height) :
    ∀ᶠ idx in along, Attracting fast slow (deltas idx ^ 3) (laps idx).bias
      (route.orbit (deltas idx) (laps idx)) (route.period (deltas idx) (laps idx)) := by
  have cont := (contDiff_infty_iff_deriv.mp shape.smooth).2.continuous
  filter_upwards [built.strict_gain shape control units, built.runs, built.integral_eq shape control cont,
    built.scale.positive] with idx gain run eq pos
  have sign := nonneg.trans_lt gain
  rw [← eq _ run.cycle.path.1 run.cycle.path.2.1] at sign
  exact (run.cycle.attracting_iff shape control).mpr (pos_of_mul_pos_right sign (pow_pos pos 3).le)

theorem Assembled.repelling (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (negative : weightedTime fast slow (deriv fast) fold height < 0) :
    ∀ᶠ idx in along, Repelling fast slow (deltas idx ^ 3) (laps idx).bias
      (route.orbit (deltas idx) (laps idx)) (route.period (deltas idx) (laps idx)) := by
  have regular : ContDiff ℝ 1 (deriv fast) := (contDiff_infty_iff_deriv.mp shape.smooth).2.of_le (by simp)
  have toward := built.weighted_limit shape control units regular
  filter_upwards [toward.eventually_lt_const negative, built.runs, built.scale.positive] with idx good run pos
  apply (run.cycle.repelling_iff shape control).mpr
  exact lt_of_not_ge fun nonneg => good.not_ge (mul_nonneg (pow_pos pos 3).le nonneg)

theorem Assembled.stability (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ᶠ idx in along, let trace := route.orbit (deltas idx) (laps idx)
      let duration := route.period (deltas idx) (laps idx)
      Hyperbolic fast slow (deltas idx ^ 3) (laps idx).bias trace duration ∧
      (0 ≤ weightedTime fast slow (deriv fast) fold height →
        Attracting fast slow (deltas idx ^ 3) (laps idx).bias trace duration) ∧
      (weightedTime fast slow (deriv fast) fold height < 0 →
        Repelling fast slow (deltas idx ^ 3) (laps idx).bias trace duration) := by
  rcases le_or_gt 0 (weightedTime fast slow (deriv fast) fold height) with nonneg | negative
  · exact (built.attracting shape control units nonneg).mono fun _ stable =>
      ⟨stable.hyperbolic, fun _ => stable, fun bad => (nonneg.not_gt bad).elim⟩
  · exact (built.repelling shape control units negative).mono fun _ unstable =>
      ⟨unstable.hyperbolic, fun bad => (negative.not_ge bad).elim, fun _ => unstable⟩

theorem escape_stability (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (positive : ∀ᶠ idx in along, 0 < eps idx)
    (recedes : Tendsto bases along atTop)
    (shallow : Tendsto (fun idx => cubeRoot (eps idx) ^ 2 * bases idx) along (𝓝 0)) :
    ∃ biases periods minima traces, CrossingFamily along fast slow fold height lower upper eps bases
      biases periods minima traces ∧ ∀ᶠ idx in along,
      Hyperbolic fast slow (eps idx) (biases idx) (traces idx) (periods idx) ∧
      (0 ≤ weightedTime fast slow (deriv fast) fold height →
        Attracting fast slow (eps idx) (biases idx) (traces idx) (periods idx)) ∧
      (weightedTime fast slow (deriv fast) fold height < 0 →
        Repelling fast slow (eps idx) (biases idx) (traces idx) (periods idx)) := by
  have data : Scale along (cubeRoot ∘ eps) bases :=
    ⟨positive.mono fun _ pos => Real.rpow_pos_of_pos pos _, recedes, shallow⟩
  obtain ⟨route, laps, built⟩ := assemble shape control units data
  refine ⟨_, _, _, _, built.family shape control units positive, ?_⟩
  filter_upwards [built.stability shape control units, positive] with idx signs pos
  simpa only [Function.comp_apply, cubeRoot_cube pos] using signs

end LongestPeriod.Passage
