module

public import Canard.PriceTracking
public import Canard.PeakBracket

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def wingAllowance (slope size scale bound budget eta : ℝ) :=
  16 * bound * budget * eta + 24 * trackingFee slope size scale bound * √eta +
    |slope| * (72 * size * √eta + 180)

def approachAllowance (slope size scale bound budget eta : ℝ) :=
  16 * bound * budget + 72 * bound + 12 * |slope| + 2 * wingAllowance slope size scale bound budget eta +
    |slope| * |Real.log √eta|

variable {fast slow weight path : ℝ → ℝ} {fold height lower upper eta delta bias cap base size scale bound budget : ℝ}
  {side start stop : ℝ}

theorem StripData.price_cont (strip : StripData fast slow fold eta delta bias cap)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (reg : Continuous weight)
    (small : eta < height) (side : ℝ) : ContinuousOn
      (fun depth => wingPrice fast slow weight fold side (height - delta ^ 2 * depth)) (Icc 0 cap) := by
  apply (wingPrice_continuous shape control reg side).comp (f := fun depth => height - delta ^ 2 * depth) (by fun_prop)
  intro depth mem
  exact ⟨sub_pos.mpr ((mul_le_mul_of_nonneg_left mem.2 (sq_nonneg _)).trans_lt (strip.depth.trans_lt small)),
    sub_le_self _ (mul_nonneg (sq_nonneg _) mem.1)⟩

theorem StripData.error_cont (strip : StripData fast slow fold eta delta bias cap)
    (arc : Crossing fast slow fold delta bias cap base path) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (reg : Continuous weight) (small : eta < height) (side : ℝ) :
    ContinuousOn (priceError fast slow weight fold height delta bias side path) (Icc 0 cap) := by
  have actual := integrand_continuous control reg (HasDerivAt.continuousOn arc.equation)
    (fun _ mem => arc.regular strip.box mem)
  have main := actual.comp (f := Neg.neg) continuous_neg.continuousOn (show MapsTo Neg.neg (Icc 0 cap) (Icc (-cap) 0)
    from fun _ mem => ⟨neg_le_neg mem.2, neg_nonpos.mpr mem.1⟩)
  exact (main.sub (strip.price_cont shape control reg small side)).div_const _

namespace WingTest
variable (data : WingTest fast slow weight fold eta delta bias cap base size scale bound budget path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (reg : Continuous weight) (small : eta < height)
include data shape control reg small

theorem charge (big : 1 ≤ start) (order : start ≤ stop) (high : stop ≤ cap)
    (wing : ∀ depth ∈ Icc start stop, SameWing side (trail path) depth) :
    |(∫ depth in start..stop, priceError fast slow weight fold height delta bias side path depth) +
      deriv (weighted slow weight 0) fold * (Real.log √stop - Real.log √start)| ≤
      wingAllowance (deriv (weighted slow weight 0) fold) size scale bound budget eta := by
  let slope := deriv (weighted slow weight 0) fold
  let fee := trackingFee slope size scale bound
  let rate := pace fast slow fold delta bias path
  let bill := priceError fast slow weight fold height delta bias side path
  let approx := swing side (trail path) rate
  have strip := data.gauge.strip
  have arc := data.gauge.arc
  have sub := Icc_subset_Icc (zero_le_one.trans big) high
  have cont : ContinuousOn bill (Icc start stop) := (strip.error_cont arc shape control reg small side).mono sub
  have regular : ContinuousOn rate (Icc start stop) := (arc.pace_continuous strip.box shape control).mono sub
  have swingCont : ContinuousOn approx (Icc start stop) := swing_continuous (arc.depth_continuous.mono sub)
    regular big wing
  have left := cont.intervalIntegrable_of_Icc (μ := volume) order
  have right := (swingCont.intervalIntegrable_of_Icc (μ := volume) order).const_mul slope
  have biasCost := intervalIntegrable_const (a := start) (b := stop) (μ := volume)
    (c := 16 * bound * budget * delta ^ 2)
  have errorCost := (regular.abs.intervalIntegrable_of_Icc (μ := volume) order).const_mul (fee * delta)
  have integral := (intervalIntegral.abs_integral_le_integral_abs (f := fun depth => bill depth - slope * approx depth)
    order).trans (intervalIntegral.integral_mono_on order (left.sub right).abs (biasCost.add errorCost)
      (fun _ mem => data.error_track shape (Icc_subset_Icc big high mem) (wing _ mem)))
  rw [intervalIntegral.integral_sub left right, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add biasCost errorCost, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul] at integral
  have width := strip.pos
  have amount := data.budgetPos
  have boundPos := data.price.nonneg
  have feePos : 0 ≤ fee := data.fee_nonneg _
  have biasBound : (stop - start) * (16 * bound * budget * delta ^ 2) ≤ 16 * bound * budget * eta := by
    rw [← strip.depth]
    exact (mul_le_mul_of_nonneg_right ((sub_le_self stop (zero_le_one.trans big)).trans high)
      (by positivity : 0 ≤ 16 * bound * budget * delta ^ 2)).trans_eq (by ring)
  have errorBound : fee * delta * (∫ depth in start..stop, |rate depth|) ≤ 24 * fee * √eta := by
    apply (mul_le_mul_of_nonneg_left (arc.trail_variation strip.box shape control big order high)
      (by positivity : 0 ≤ fee * delta)).trans
    rw [show fee * delta * (24 * √stop) = 24 * fee * (delta * √stop) by ring]
    exact mul_le_mul_of_nonneg_left (strip.sqrt_bound high) (by positivity)
  have estimate := integral.trans (add_le_add biasBound errorBound)
  have residue := mul_le_mul_of_nonneg_left (data.gauge.swing_integral shape control big order high wing)
    (abs_nonneg slope)
  rw [← abs_mul] at residue
  apply le_trans _ (add_le_add estimate residue)
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  dsimp only [bill, slope, rate, approx]
  ring

theorem both_wings :
    |(∫ depth in (0 : ℝ)..base, priceError fast slow weight fold height delta bias (-1) path depth) +
      (∫ depth in base..cap, priceError fast slow weight fold height delta bias 1 path depth) +
      deriv (weighted slow weight 0) fold * logWidth delta| ≤
      approachAllowance (deriv (weighted slow weight 0) fold) size scale bound budget eta := by
  have strip := data.gauge.strip
  have arc := data.gauge.arc
  have cont := strip.error_cont arc shape control reg small (-1)
  have high := data.large.trans arc.whereAt.2
  have tiny := abs_uniform_integral (func := priceError fast slow weight fold height delta bias (-1) path)
    zero_le_one (fun _ mem => data.error_start shape (by norm_num) mem)
  rw [sub_zero, mul_one] at tiny
  have first := data.charge shape control reg small le_rfl data.large arc.whereAt.2
    (fun _ mem => arc.left_wing (Icc_subset_Icc_left zero_le_one mem))
  have last := data.charge shape control reg small data.large arc.whereAt.2 le_rfl (fun _ mem => arc.middle_wing mem)
  have pos := strip.pos
  have log : Real.log √cap = Real.log √eta + logWidth delta := by
    rw [← strip.depth, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le,
      Real.log_mul pos.ne' (Real.sqrt_pos_of_pos (zero_lt_one.trans_le high)).ne', logWidth, Real.log_inv]
    ring
  rw [Real.sqrt_one, Real.log_one, sub_zero] at first
  rw [log] at last
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cont.mono (Icc_subset_Icc_right high)).intervalIntegrable_of_Icc zero_le_one)
    ((cont.mono (Icc_subset_Icc zero_le_one arc.whereAt.2)).intervalIntegrable_of_Icc data.large),
    approachAllowance, ← abs_mul]
  have extra := abs_le.mp (le_refl |deriv (weighted slow weight 0) fold * Real.log √eta|)
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp tiny, abs_le.mp first, abs_le.mp last, extra])

end WingTest
end LongestPeriod.Passage
