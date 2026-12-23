module

public import Canard.WingIntegral
public import Canard.TransmissionRemainder

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage

def weightedGap (fast slow weight : ℝ → ℝ) (fold level : ℝ) :=
  wingPrice fast slow weight fold 1 level - wingPrice fast slow weight fold (-1) level

def weightedLoss (fast slow weight : ℝ → ℝ) (fold height start : ℝ) :=
  ∫ level in start..height, weightedGap fast slow weight fold level

variable {fast slow weight path : ℝ → ℝ} {fold height lower upper eta delta bias cap base size scale bound budget : ℝ}
  {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {family : Index → Lap}

theorem loss_one (fast slow : ℝ → ℝ) (fold height start : ℝ) :
    weightedLoss fast slow (fun _ => 1) fold height start = loss fast slow fold height start := by
  norm_num [weightedLoss, weightedGap, loss, wingPrice, weighted, wingBranch]

theorem depth_substitution (func : ℝ → ℝ) (height delta stop : ℝ) :
    (∫ level in height - delta ^ 2 * stop..height, func level) =
      delta ^ 2 * ∫ depth in (0 : ℝ)..stop, func (height - delta ^ 2 * depth) := by
  have diff (arg : ℝ) : HasDerivAt (fun depth => height - delta ^ 2 * depth) (-(delta ^ 2)) arg := by
    simpa only [mul_one] using ((hasDerivAt_id' arg).const_mul (delta ^ 2)).const_sub height
  have change := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (f := fun depth => height - delta ^ 2 * depth)
    (f' := fun _ => -(delta ^ 2)) (a := 0) (b := stop) (g := func) (by fun_prop)
    (fun arg _ => diff arg) (fun _ _ => neg_nonpos.mpr (sq_nonneg _))
  rw [mul_zero, sub_zero, intervalIntegral.integral_mul_const] at change
  rw [intervalIntegral.integral_symm, ← change]
  simp only [Function.comp_def]
  ring

theorem StripData.price_identity (strip : StripData fast slow fold eta delta bias cap)
    (arc : Crossing fast slow fold delta bias cap base path) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (reg : Continuous weight) (small : eta ∈ Ioo 0 height) :
    cost slow weight fold delta bias path (-cap) 0 -
      (∫ pos in fold..middle fast fold (height - eta), weight pos * clockRate fast slow pos) +
      weightedLoss fast slow weight fold height (height - delta ^ 2 * base) =
    delta ^ 3 * ((∫ depth in (0 : ℝ)..base, priceError fast slow weight fold height delta bias (-1) path depth) +
      ∫ depth in base..cap, priceError fast slow weight fold height delta bias 1 path depth) := by
  let gap := fun depth => weightedGap fast slow weight fold (height - delta ^ 2 * depth)
  let bill := priceError fast slow weight fold height delta bias 1 path
  have regular := strip.error_cont arc shape control reg small.2 1
  have positive := strip.price_cont shape control reg small.2 1
  have diff : ContinuousOn gap (Icc 0 cap) := positive.sub (strip.price_cont shape control reg small.2 (-1))
  have split : priceError fast slow weight fold height delta bias (-1) path = fun depth => bill depth + gap depth / delta := by
    funext depth
    simp only [bill, priceError, gap, weightedGap]
    ring
  have one := (regular.mono (Icc_subset_Icc_right arc.whereAt.2)).intervalIntegrable_of_Icc (μ := volume) arc.whereAt.1
  have two := (regular.mono (Icc_subset_Icc_left arc.whereAt.1)).intervalIntegrable_of_Icc (μ := volume) arc.whereAt.2
  have extra := ((diff.mono (Icc_subset_Icc_right arc.whereAt.2)).intervalIntegrable_of_Icc
    (μ := volume) arc.whereAt.1).div_const delta
  have actual := integrand_continuous control reg (HasDerivAt.continuousOn arc.equation)
    (fun _ mem => arc.regular strip.box mem)
  have cont : ContinuousOn (fun depth => integrand slow weight fold delta bias path (-depth)) (Icc 0 cap) :=
    actual.comp (f := Neg.neg) continuous_neg.continuousOn (show MapsTo Neg.neg (Icc 0 cap) (Icc (-cap) 0)
    from fun _ mem => ⟨neg_le_neg mem.2, neg_nonpos.mpr mem.1⟩)
  have inside : height - eta ∈ Ioo 0 height := ⟨sub_pos.mpr small.2, sub_lt_self _ small.1⟩
  have main : (∫ pos in fold..middle fast fold (height - eta), weight pos * clockRate fast slow pos) =
      delta ^ 2 * ∫ depth in (0 : ℝ)..cap, wingPrice fast slow weight fold 1 (height - delta ^ 2 * depth) := by
    rw [← reference_integral shape control reg inside, ← depth_substitution, strip.depth]
    simp only [wingPrice, wingBranch, ite_true, reference]
  have pos := strip.pos
  rw [main, split, intervalIntegral.integral_add one extra, add_right_comm, intervalIntegral.integral_add_adjacent_intervals
    one two, weightedLoss, depth_substitution]
  unfold priceError
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (cont.intervalIntegrable_of_Icc strip.box.nonneg)
    (positive.intervalIntegrable_of_Icc strip.box.nonneg), intervalIntegral.integral_comp_neg, neg_zero,
    intervalIntegral.integral_div, cost]
  unfold gap
  field_simp

theorem Assembled.wing_tests (built : Assembled along deltas bases route family) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) (reg : ContDiff ℝ ∞ weight) :
    ∃ size scale bound, ∀ᶠ idx in along, WingTest fast slow weight fold route.eta (deltas idx) (family idx).bias
      (route.eta / deltas idx ^ 2) (bases idx) size scale bound route.scale (family idx).foldPath := by
  obtain ⟨size, ready⟩ := built.gauge shape control units
  obtain ⟨scale, profile⟩ := root_control shape control units
  obtain ⟨bound, price⟩ := price_control shape.negative control reg
  refine ⟨size, scale, bound, ?_⟩
  filter_upwards [ready, built.runs, built.scale.recedes.eventually_ge_atTop 1, built.scale.small.eventually_le_const
    zero_lt_one, built.passage.entrance.escape.biasSmall.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 1/4)]
    with idx test run large thin small
  exact ⟨test, profile, price, built.passage.entrance.narrow, large, thin, small, route.positive.le, run.tiny.le⟩

theorem Assembled.approach_cost (built : Assembled along deltas bases route family) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) (reg : ContDiff ℝ ∞ weight) :
    (fun idx => cost slow weight fold (deltas idx) (family idx).bias (family idx).foldPath (-(route.eta / deltas idx ^ 2)) 0 -
      (∫ pos in fold..middle fast fold (height - route.eta), weight pos * clockRate fast slow pos) +
      weightedLoss fast slow weight fold height (height - deltas idx ^ 2 * bases idx) +
      deltas idx ^ 3 * deriv (weighted slow weight 0) fold * logWidth (deltas idx)) =O[along]
        (fun idx => deltas idx ^ 3) := by
  obtain ⟨size, scale, bound, ready⟩ := built.wing_tests shape control units reg
  refine IsBigO.of_bound (approachAllowance (deriv (weighted slow weight 0) fold) size scale bound route.scale route.eta) ?_
  filter_upwards [ready] with idx test
  have small := built.passage.entrance.inside
  have approx := test.both_wings shape control reg.continuous small.2
  rw [test.gauge.strip.price_identity test.gauge.arc shape control reg.continuous small, mul_assoc (_ ^ 3),
    ← mul_add, norm_mul, mul_comm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right approx (norm_nonneg _)

end LongestPeriod.Passage
