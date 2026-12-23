module

public import Canard.PriceChord
public import Canard.UpperIntegral

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def wingPrice (fast slow weight : ℝ → ℝ) (fold side level : ℝ) :=
  weighted slow weight 0 (wingBranch fast fold side level)

def priceError (fast slow weight : ℝ → ℝ) (fold height delta bias side : ℝ) (path : ℝ → ℝ) (depth : ℝ) :=
  (integrand slow weight fold delta bias path (-depth) -
    wingPrice fast slow weight fold side (height - delta ^ 2 * depth)) / delta

def trackingFee (slope size scale bound : ℝ) := 18 * bound * scale + |slope| * (30 * scale ^ 2 + 2 * size)

structure WingTest (fast slow weight : ℝ → ℝ) (fold eta delta bias cap base size scale bound budget : ℝ)
    (path : ℝ → ℝ) : Prop where
  gauge : GaugeControl fast slow fold eta delta bias cap base size path
  roots : RootControl fast fold scale
  price : PriceControl slow weight fold bound
  narrow : 6 * √eta ≤ -fold
  large : 1 ≤ base
  thin : delta ≤ 1
  small : |bias| ≤ 1 / 4
  budgetPos : 0 ≤ budget
  tiny : |bias| ≤ budget * delta ^ 3

variable {fast slow weight path : ℝ → ℝ} {fold height lower upper eta delta bias cap base size scale bound budget : ℝ}
  {side depth coord top : ℝ}

theorem wingPrice_continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (reg : Continuous weight) (side : ℝ) : ContinuousOn (wingPrice fast slow weight fold side) (Ioc 0 height) := by
  have cont := (wingBranch_continuous shape side).mono Ioc_subset_Icc_self
  refine (reg.comp_continuousOn cont).mul ((continuousOn_const.sub
    (control.smooth.continuous.comp_continuousOn cont)).inv₀ ?_)
  intro level mem
  apply sub_ne_zero.mpr
  apply ((control.sign control.zero_in control.zero _).1 _).ne'
  unfold wingBranch
  split
  · exact middle_negative shape mem
  exact (shape.left_spec (Ioc_subset_Icc_self mem)).1.trans_lt shape.negative

namespace WingTest
variable (data : WingTest fast slow weight fold eta delta bias cap base size scale bound budget path)
include data

theorem fits (small : |coord| ≤ wall cap) : fold + delta * coord ∈ priceBand fold := by
  have strip := data.gauge.strip
  have bound : |delta * coord| ≤ 3 / 4 * (-fold) := by
    rw [abs_mul, abs_of_pos strip.pos]
    exact (mul_le_mul_of_nonneg_left small strip.pos.le).trans
      (strip.short_wall (data.large.trans data.gauge.arc.whereAt.2) data.narrow)
  exact ⟨by linarith [(abs_le.mp bound).1], by linarith [(abs_le.mp bound).2]⟩

theorem fee_nonneg (slope : ℝ) : 0 ≤ trackingFee slope size scale bound := by
  have := data.gauge.size_pos
  have := data.roots.positive
  have := data.price.nonneg
  unfold trackingFee
  positivity

theorem error_linear (height : ℝ) (mem : depth ∈ Icc 0 cap) (big : 1 ≤ top) (high : depth ≤ top)
    (root : RootAt fast fold delta side depth (turnRoot fast fold height delta side depth)) :
    |priceError fast slow weight fold height delta bias side path depth - deriv (weighted slow weight 0) fold *
      (trail path depth - turnRoot fast fold height delta side depth)| ≤
    16 * bound * budget * delta ^ 2 + 6 * bound * delta * (|trail path depth - turnRoot fast fold height delta side depth| * √top) := by
  have width := data.gauge.strip.pos
  have nonneg := data.price.nonneg
  have one := data.fits ((data.gauge.arc.above _ mem).trans (wall_mono mem.2))
  have two := data.fits (root.inside.trans (wall_mono mem.2))
  have shift := data.price.shift one data.small (data.gauge.arc.drift_bounds data.gauge.strip.box mem).1
  have linear := data.price.linear width one two (data.gauge.arc.trail_size mem big high)
    (root.inside.trans ((wall_mono high).trans (wall_ratio big)))
  unfold priceError wingPrice integrand
  rw [← turnRoot_coord _ _ _ _ _ width]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ linear)
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos width, div_le_iff₀ width]
  exact shift.trans ((mul_le_mul_of_nonneg_left data.tiny (by positivity : 0 ≤ 16 * bound)).trans_eq (by ring))

theorem error_track (shape : H1 fast fold height) (mem : depth ∈ Icc 1 cap)
    (here : SameWing side (trail path) depth) :
    |priceError fast slow weight fold height delta bias side path depth - deriv (weighted slow weight 0) fold *
      swing side (trail path) (pace fast slow fold delta bias path) depth| ≤
    16 * bound * budget * delta ^ 2 + trackingFee (deriv (weighted slow weight 0) fold) size scale bound * delta *
      |pace fast slow fold delta bias path depth| := by
  have inside := Icc_subset_Icc_left (zero_le_one : (0 : ℝ) ≤ 1) mem
  have root := data.gauge.strip.root shape here.unit inside
  obtain ⟨gap, track⟩ := data.gauge.track shape data.roots data.narrow mem here root
  have linear := data.error_linear height inside mem.1 le_rfl root
  have width := data.gauge.strip.pos
  have nonneg := data.price.nonneg
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add linear (le_refl _)).trans
  rw [← mul_sub, abs_mul]
  exact (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left gap
    (by positivity : 0 ≤ 6 * bound * delta))) (mul_le_mul_of_nonneg_left track (abs_nonneg _))).trans_eq
    (by unfold trackingFee; ring)

theorem error_start (shape : H1 fast fold height) (unit : |side| = 1) (mem : depth ∈ Icc 0 1) :
    |priceError fast slow weight fold height delta bias side path depth| ≤
      16 * bound * budget + 72 * bound + 12 * |deriv (weighted slow weight 0) fold| := by
  have inside := Icc_subset_Icc_right (data.large.trans data.gauge.arc.whereAt.2) mem
  have root := data.gauge.strip.root shape unit inside
  have linear := data.error_linear height inside le_rfl mem.2 root
  have width := data.gauge.strip.pos
  have nonneg := data.price.nonneg
  have good := data.budgetPos
  have gap := (abs_sub _ _).trans (add_le_add (data.gauge.arc.trail_size inside le_rfl mem.2)
    (root.inside.trans ((wall_mono mem.2).trans (wall_ratio le_rfl))))
  norm_num at linear gap
  rw [← sub_zero (priceError ..)]
  refine (abs_sub_le _ _ _).trans (add_le_add (linear.trans ?_) ?_)
  swap
  · rw [sub_zero, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right gap (abs_nonneg _)
  have tiny := pow_le_one₀ width.le data.thin (n := 2)
  apply add_le_add (mul_le_of_le_one_right (by positivity) tiny)
  exact (mul_le_mul (mul_le_of_le_one_right (by positivity) data.thin) gap (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

end WingTest
end LongestPeriod.Passage
