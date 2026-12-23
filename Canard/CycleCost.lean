module

public import Canard.RegularCosts

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow weight : ℝ → ℝ} {fold height lower upper delta : ℝ}
  {deltas bases : Index → ℝ} {route : Route fast slow fold height} {lap : Lap} {laps : Index → Lap}

def Route.foldCost (route : Route fast slow fold height) (weight : ℝ → ℝ) (delta : ℝ) (lap : Lap) :=
  cost slow weight fold delta lap.bias lap.foldPath (-(route.eta / delta ^ 2)) lap.stop

def Route.jumpCost (route : Route fast slow fold height) (weight : ℝ → ℝ) (delta : ℝ) (lap : Lap) :=
  delta ^ 3 * Jump.integral fast weight lap.jump (fold + route.radius) route.port

def Route.slowCost (route : Route fast slow fold height) (weight : ℝ → ℝ) (delta : ℝ) (lap : Lap) :=
  Central.slowIntegral weight route.cut lap.center + (lap.beforeCost slow weight +
    (route.foldCost weight delta lap + route.jumpCost weight delta lap) + lap.afterCost slow weight)

theorem Route.slowCost_one (route : Route fast slow fold height) (lap : Lap) (pos : 0 < delta) :
    route.slowCost (fun _ => 1) delta lap = delta ^ 3 * route.period delta lap := by
  rw [slowCost, period, Central.time_eq, Branch.outerTime, elapsed, upperTime, foldCost, cost_time _ _ _ _ _ _ _ pos,
    jumpCost, Jump.integral_time, Lap.beforeCost, Lap.afterCost]
  unfold duration
  have positive := pow_pos pos 3
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ positive.ne', one_mul, Branch.integral_time _ _ _ _ _ positive]
  rfl

theorem Assembled.jump_cost (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (regular : Continuous weight) :
    (fun idx => route.jumpCost weight (deltas idx) (laps idx)) =O[along] (fun idx => deltas idx ^ 3) := by
  obtain ⟨size, _, bound⟩ := route.channel.integral_bound shape regular
  refine IsBigO.of_bound size ?_
  filter_upwards [built.runs] with idx run
  rw [Route.jumpCost, norm_mul, mul_comm, Real.norm_eq_abs (Jump.integral ..)]
  exact mul_le_mul_of_nonneg_right (bound _ _ _ _ run.jump) (norm_nonneg _)

theorem Assembled.regular_expansion (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (regular : ContDiff ℝ 1 weight) :
    (fun idx => route.slowCost weight (deltas idx) (laps idx) - route.foldCost weight (deltas idx) (laps idx) -
      (∫ pos in middle fast fold (height - route.eta)..right fast height, weight pos * clockRate fast slow pos) -
      deltas idx ^ 2 * (laps idx).stop * Branch.integrand slow weight 0 (right fast height)) =O[along]
      (fun idx => deltas idx ^ 3) := by
  have all := (((built.middle_cost shape control regular).add (built.central_cost shape control regular.continuous)).add
    (built.right_cost shape control units regular)).add (built.jump_cost shape regular.continuous)
  let total := fun pos => weight pos * clockRate fast slow pos
  have integrable (start stop : ℝ) : IntervalIntegrable total volume start stop :=
    (regular.continuous.mul (clock_continuous shape control)).intervalIntegrable _ _
  have join := intervalIntegral.integral_add_adjacent_intervals (integrable (middle fast fold (height - route.eta))
    (-route.cut)) (integrable _ route.cut)
  have last := intervalIntegral.integral_add_adjacent_intervals (integrable (middle fast fold (height - route.eta))
    route.cut) (integrable _ (right fast height))
  unfold total at join last
  refine all.congr' (Eventually.of_forall fun idx => ?_) EventuallyEq.rfl
  dsimp only [Pi.add_apply, Route.slowCost]
  rw [← last, ← join]
  ring

theorem Assembled.slow_limit (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (regular : ContDiff ℝ 1 weight) :
    Tendsto (fun idx => route.slowCost weight (deltas idx) (laps idx)) along
      (𝓝 (weightedTime fast slow weight fold height)) := by
  have error := (built.regular_expansion shape control units regular).trans_tendsto
    (built.scale.cube.mono_right nhdsWithin_le_nhds)
  have correction := ((built.scale.small.pow 2).mul (built.passage.stop_limit shape control units)).mul_const
    (Branch.integrand slow weight 0 (right fast height))
  have upper := built.passage.integral_limit shape control units regular.continuous
  have cont : Continuous (fun pos => weight pos * clockRate fast slow pos) :=
    regular.continuous.mul (clock_continuous shape control)
  let fixed := ∫ pos in middle fast fold (height - route.eta)..right fast height, weight pos * clockRate fast slow pos
  have combo := upper.add ((error.add correction).add_const fixed)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, sub_add_cancel] at combo
  rw [weightedTime_eq shape control regular.continuous,
    ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable fold
      (middle fast fold (height - route.eta))) (cont.intervalIntegrable _ (right fast height))]
  exact combo.congr' (Eventually.of_forall fun idx => by dsimp only [fixed, Route.foldCost]; ring)

theorem Assembled.period_limit (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    Tendsto (fun idx => deltas idx ^ 3 * route.period (deltas idx) (laps idx)) along
      (𝓝 (slowTime fast slow fold height)) := by
  have result := built.slow_limit shape control units (contDiff_const (c := (1 : ℝ)))
  simp only [weightedTime, one_mul] at result
  exact result.congr' (built.scale.positive.mono fun _ pos => route.slowCost_one _ pos)

end LongestPeriod.Passage
