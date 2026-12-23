module

public import Canard.ApproachCost
public import Canard.AiryPrecision

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage

def wingWidth (fast : ℝ → ℝ) (fold height delta depth : ℝ) :=
  turnRoot fast fold height delta 1 depth - turnRoot fast fold height delta (-1) depth

variable {fast slow weight path : ℝ → ℝ} {fold height lower upper eta delta bias cap base size scale bound budget : ℝ}
  {depth side coeff : ℝ} {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {route : Route fast slow fold height} {family : Index → Lap} {laps : Plane → Lap}

theorem StripData.wing_width (strip : StripData fast slow fold eta delta bias cap)
    (shape : H1 fast fold height) (mem : depth ∈ Icc 0 cap) :
    |wingWidth fast fold height delta depth| ≤ 4 * √depth := by
  have one := strip.root shape (abs_one : |(1 : ℝ)| = 1) mem
  have two := strip.root shape (by norm_num : |(-1 : ℝ)| = 1) mem
  exact (abs_sub _ _).trans ((add_le_add one.bounds.2 two.bounds.2).trans_eq (by ring))

theorem StripData.wing_approx (strip : StripData fast slow fold eta delta bias cap)
    (shape : H1 fast fold height) (profile : RootControl fast fold scale) (mem : depth ∈ Icc 0 cap) :
    |wingWidth fast fold height delta depth - 2 * rim 1 depth| ≤ 8 * scale * delta * depth := by
  have estimate {side : ℝ} (unit : |side| = 1) :
      |turnRoot fast fold height delta side depth - rim side depth| ≤ 4 * scale * delta * depth := by
    have root := strip.root shape unit mem
    apply root.approx profile strip.pos
    rw [abs_mul, abs_of_pos strip.pos]
    exact (mul_le_mul_of_nonneg_left (root.inside.trans (wall_mono mem.2)) strip.pos.le).trans strip.narrow
  have high := abs_le.mp (estimate (abs_one : |(1 : ℝ)| = 1))
  have low := abs_le.mp (estimate (by norm_num : |(-1 : ℝ)| = 1))
  rw [show rim (-1) depth = -rim 1 depth by simp [rim]] at low
  unfold wingWidth
  exact abs_le.mpr (by constructor <;> linarith only [high, low])

namespace WingTest
variable (data : WingTest fast slow weight fold eta delta bias cap base size scale bound budget path)
  (shape : H1 fast fold height)
include data shape

theorem gap_approx (mem : depth ∈ Icc 0 base) :
    |weightedGap fast slow weight fold (height - delta ^ 2 * depth) / delta -
      2 * deriv (weighted slow weight 0) fold * rim 1 depth| ≤
      (24 * bound + 8 * scale * |deriv (weighted slow weight 0) fold|) * delta * base := by
  have strip := data.gauge.strip
  have sub := Icc_subset_Icc_right data.gauge.arc.whereAt.2 mem
  have width := strip.pos
  have nonneg := data.price.nonneg
  have large := data.roots.positive
  have shorten := (wall_mono mem.2).trans (wall_ratio data.large)
  have one := strip.root shape (abs_one : |(1 : ℝ)| = 1) sub
  have two := strip.root shape (by norm_num : |(-1 : ℝ)| = 1) sub
  have fits := wall_mono sub.2
  have linear := data.price.linear width (data.fits (one.inside.trans fits)) (data.fits (two.inside.trans fits))
    (one.inside.trans shorten) (two.inside.trans shorten)
  rw [turnRoot_coord _ _ _ _ _ width, turnRoot_coord _ _ _ _ _ width] at linear
  have distance := (strip.wing_width shape sub).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mem.2) (by norm_num : (0 : ℝ) ≤ 4))
  have loss := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right distance (Real.sqrt_nonneg base))
    (by positivity : 0 ≤ 6 * bound * delta)
  rw [mul_assoc 4, Real.mul_self_sqrt data.gauge.arc.whereAt.1] at loss
  have near := (strip.wing_approx shape data.roots sub).trans
    (mul_le_mul_of_nonneg_left mem.2 (by positivity : 0 ≤ 8 * scale * delta))
  have second := mul_le_mul_of_nonneg_left near (abs_nonneg (deriv (weighted slow weight 0) fold))
  rw [← abs_mul, mul_sub, mul_left_comm _ 2, ← mul_assoc 2] at second
  exact (abs_sub_le _ _ _).trans ((add_le_add (linear.trans loss) second).trans_eq (by ring))

theorem loss_bound (control : H2 slow fold lower upper) (reg : Continuous weight) (small : eta < height) :
    |weightedLoss fast slow weight fold height (height - delta ^ 2 * base) -
      delta ^ 3 * (2 * deriv (weighted slow weight 0) fold * action base)| ≤
    (24 * bound + 8 * scale * |deriv (weighted slow weight 0) fold|) * (delta * base ^ 2) * delta ^ 3 := by
  have strip := data.gauge.strip
  have valid := data.gauge.arc.whereAt
  have one := strip.price_cont shape control reg small 1
  have two := strip.price_cont shape control reg small (-1)
  have cont : ContinuousOn (fun depth => weightedGap fast slow weight fold (height - delta ^ 2 * depth) / delta)
      (Icc 0 base) := ((one.sub two).div_const delta).mono (Icc_subset_Icc_right valid.2)
  have main := cont.intervalIntegrable_of_Icc (μ := volume) valid.1
  have first := ((rim_continuous 1).intervalIntegrable (μ := volume) 0 base).const_mul
    (2 * deriv (weighted slow weight 0) fold)
  have estimate := abs_uniform_integral (func := fun depth => weightedGap fast slow weight fold
    (height - delta ^ 2 * depth) / delta - 2 * deriv (weighted slow weight 0) fold * rim 1 depth) valid.1
      (fun _ mem => data.gap_approx shape mem)
  rw [intervalIntegral.integral_sub main first, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    rim_integral _ le_rfl valid.1, show action 0 = 0 by simp [action, depthPower], mul_zero, sub_zero, one_mul, sub_zero]
    at estimate
  have pos := strip.pos
  rw [weightedLoss, depth_substitution]
  apply le_trans _ ((mul_le_mul_of_nonneg_right estimate (pow_pos pos 3).le).trans_eq (by ring))
  rw [← abs_of_pos (pow_pos pos 3), ← abs_mul, abs_of_pos (pow_pos pos 3)]
  apply le_of_eq
  congr 1
  field_simp

end WingTest

theorem Assembled.critical_loss (built : Atlas route laps) (scale : Scale along deltas bases)
    (localData : LocalData fast slow fold height lower upper 0 coeff) (reg : ContDiff ℝ ∞ weight)
    (critical : ∀ᶠ idx in along, deriv (route.periodAt laps (deltas idx)) (bases idx) = 0) :
    (fun idx => weightedLoss fast slow weight fold height (height - deltas idx ^ 2 * bases idx) -
      deltas idx ^ 3 * (2 * deriv (weighted slow weight 0) fold * logWidth (deltas idx))) =O[along]
        (fun idx => deltas idx ^ 3) := by
  have chosen := built.reindex scale
  obtain ⟨size, factor, bound, ready⟩ := chosen.wing_tests localData.shape localData.bias localData.units reg
  let slope := deriv (weighted slow weight 0) fold
  have approx : (fun idx => weightedLoss fast slow weight fold height (height - deltas idx ^ 2 * bases idx) -
      deltas idx ^ 3 * (2 * slope * action (bases idx))) =O[along] (fun idx => deltas idx ^ 3) := by
    refine IsBigO.of_bound (24 * bound + 8 * factor * |slope|) ?_
    filter_upwards [ready, (built.critical_powers scale localData critical 2).eventually_le_const zero_lt_one,
      scale.positive] with idx test tiny pos
    have := test.price.nonneg
    have := test.roots.positive
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos pos 3)]
    exact (test.loss_bound localData.shape localData.bias reg.continuous chosen.passage.entrance.inside.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) tiny) (by positivity))
  have correction := ((built.critical_action scale localData critical).const_mul_left (2 * slope)).mul
    (isBigO_refl (fun idx => deltas idx ^ 3) along)
  simp only [one_mul] at correction
  exact (approx.add correction).congr (fun idx => by dsimp [slope]; ring) (fun _ => rfl)

end LongestPeriod.Passage
