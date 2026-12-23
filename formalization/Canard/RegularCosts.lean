module

public import Canard.OrbitLimit
public import Canard.BranchIntegral
public import Canard.UpperIntegral

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
namespace LongestPeriod

variable {fast slow weight : ℝ → ℝ} {fold height lower upper cut root : ℝ}

namespace Branch

theorem integrand_slope (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (weight : ℝ → ℝ) {pos : ℝ} (away : pos ≠ 0) :
    integrand slow weight 0 pos * deriv fast pos = weight pos * clockRate fast slow pos := by
  have eq := density_mul_slope shape control away
  simp only [density, zero_sub, inv_neg, neg_mul, neg_inj] at eq
  rw [integrand, sub_zero, div_eq_mul_inv, mul_assoc, eq]

theorem reduced_right (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (weight : ℝ → ℝ) (positive : 0 < cut) (inside : cut < root) :
    reduced fast slow weight cut root = ∫ pos in cut..root, weight pos * clockRate fast slow pos := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le inside.le]
  exact fun _ mem => integrand_slope shape control weight (positive.trans_le mem.1).ne'

theorem reduced_middle (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (weight : ℝ → ℝ) (positive : 0 < cut) (inside : cut < -root) :
    reduced (mirror fast) (reverseSpeed slow) (mirror weight) cut (-root) =
      ∫ pos in root..-cut, weight pos * clockRate fast slow pos := by
  have change := intervalIntegral.integral_comp_neg (a := cut) (b := -root)
    (fun pos => weight pos * clockRate fast slow pos)
  rw [neg_neg] at change
  rw [← change]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le inside.le]
  intro pos mem
  have diff : deriv (mirror fast) pos = -deriv fast (-pos) := by
    change deriv (fast ∘ Neg.neg) pos = _
    rw [((shape.diff (-pos)).hasDerivAt.comp pos (hasDerivAt_id' pos).neg).deriv]
    simp
  dsimp only
  rw [← integrand_slope shape control weight (neg_lt_zero.mpr (positive.trans_le mem.1)).ne, diff]
  simp only [integrand, reverseSpeed, mirror, sub_zero, div_neg, neg_mul_neg]

end Branch

namespace Passage

variable {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {laps : Index → Lap}

def Lap.beforeCost (lap : Lap) (slow weight : ℝ → ℝ) :=
  Branch.integral (Branch.reverseSpeed slow) (Branch.mirror weight) (-lap.bias) lap.first lap.before

def Lap.afterCost (lap : Lap) (slow weight : ℝ → ℝ) :=
  Branch.integral slow weight lap.bias lap.last lap.after

theorem Assembled.central_cost (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (regular : Continuous weight) :
    (fun idx => Central.slowIntegral weight route.cut (laps idx).center -
      ∫ pos in -route.cut..route.cut, weight pos * clockRate fast slow pos) =O[along] (fun idx => deltas idx ^ 3) := by
  obtain ⟨bound, _, estimate⟩ := route.corridor.slow_time shape control (route.sections.short shape)
    route.scale regular.continuousOn
  refine IsBigO.of_bound bound ?_
  filter_upwards [built.runs, built.scale.positive, built.scale.cube.eventually estimate] with idx run pos ready
  simp only [Real.norm_eq_abs, abs_of_pos (pow_pos pos 3)]
  exact ready _ run.tiny.le _ run.circuit.closed.segment

theorem Assembled.middle_cost (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (regular : ContDiff ℝ 1 weight) :
    (fun idx => (laps idx).beforeCost slow weight - ∫ pos in middle fast fold (height - route.eta)..-route.cut,
      weight pos * clockRate fast slow pos) =O[along] (fun idx => deltas idx ^ 3) := by
  have smooth : ContDiff ℝ 1 (Branch.mirror weight) := regular.comp contDiff_neg
  obtain ⟨size, _, _, _, estimate⟩ := route.sections.middlePart.weighted smooth route.positive
  refine IsBigO.of_bound size ?_
  filter_upwards [built.runs, built.scale.positive, built.scale.cube.eventually estimate] with idx run pos ready
  have bound := ready (-(laps idx).bias) (by rw [abs_neg]; exact run.tiny.le) _ _ _ _ run.circuit.legs.first
  rw [Branch.reduced_middle shape control weight route.sections.positive route.sections.middlePart.inner.1] at bound
  simpa only [Lap.beforeCost, Real.norm_eq_abs, abs_of_pos (pow_pos pos 3), sub_self, zero_mul,
    sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using bound

theorem Assembled.entry_size (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∃ bound : ℝ, ∀ᶠ idx in along, ((laps idx).jump route.port - height) ^ 2 ≤ bound * deltas idx ^ 3 := by
  let size := route.channel.cost + (Airy.airyPole + 1)
  refine ⟨size ^ 2, ?_⟩
  filter_upwards [built.runs, built.scale.positive, built.scale.small.eventually_lt_const zero_lt_one,
    built.passage.departure.solutions, (built.passage.stop_limit shape control units).eventually_lt_const
      (lt_add_one _)] with idx run pos tiny exit short
  have jump := run.jump.estimate (pow_pos pos 3) run.bounded _ (right_mem_Icc.mpr route.channel.order.le)
  have increase : |(laps idx).jump route.port - height| ≤ deltas idx ^ 2 * size := by
    refine (abs_sub_le _ (exitAt height (deltas idx) (laps idx).stop) _).trans ?_
    unfold size
    rw [show exitAt height (deltas idx) (laps idx).stop - height = deltas idx ^ 2 * (laps idx).stop by
      unfold exitAt; ring, abs_mul, abs_of_pos (pow_pos pos 2), abs_of_pos exit.pos, mul_add]
    exact add_le_add (jump.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one pos.le tiny.le
      (by decide : 2 ≤ 3)) route.channel.cost_pos.le)) (mul_le_mul_of_nonneg_left short.le (sq_nonneg _))
  calc
    _ ≤ (deltas idx ^ 2 * size) ^ 2 := sq_le_sq.mpr (increase.trans (le_abs_self _))
    _ = size ^ 2 * deltas idx ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le tiny.le (by decide : 3 ≤ 4)) (sq_nonneg _)

theorem Assembled.right_cost (built : Assembled along deltas bases route laps)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (regular : ContDiff ℝ 1 weight) :
    (fun idx => (laps idx).afterCost slow weight -
      (∫ pos in route.cut..right fast height, weight pos * clockRate fast slow pos) -
      deltas idx ^ 2 * (laps idx).stop * Branch.integrand slow weight 0 (right fast height)) =O[along]
      (fun idx => deltas idx ^ 3) := by
  obtain ⟨size, bend, _, convex, estimate⟩ := route.sections.rightPart.weighted regular route.positive
  obtain ⟨bound, quad⟩ := built.entry_size shape control units
  let rate := Branch.integrand slow weight 0 (right fast height)
  refine IsBigO.of_bound (size + bend * bound + route.channel.cost * |rate|) ?_
  filter_upwards [built.runs, built.scale.positive, built.scale.cube.eventually estimate, quad]
    with idx run pos ready small
  have jump := run.jump.estimate (pow_pos pos 3) run.bounded _ (right_mem_Icc.mpr route.channel.order.le)
  have result := ready _ run.tiny.le _ _ _ _ run.circuit.legs.last
  rw [Branch.reduced_right shape control weight route.sections.positive route.sections.rightPart.inner.1] at result
  simp only [Real.norm_eq_abs, abs_of_pos (pow_pos pos 3), Lap.afterCost]
  rw [show deltas idx ^ 2 * (laps idx).stop * rate = ((laps idx).jump route.port - height) * rate -
    ((laps idx).jump route.port - exitAt height (deltas idx) (laps idx).stop) * rate by unfold exitAt; ring,
    ← sub_add, add_mul, add_mul, mul_assoc bend, mul_right_comm route.channel.cost, mul_comm route.channel.cost]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (result.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left small convex)))
    (mul_le_mul_of_nonneg_right jump (abs_nonneg _))

end Passage
end LongestPeriod
