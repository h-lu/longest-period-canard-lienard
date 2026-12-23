module

public import Canard.BendControl

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def correctionWeight (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  (responseChange fast slow fold delta bias cap base path (priceMarginal slow fold delta bias) level +
    deriv (density slow 0) fold * (slopeBend fast slow fold delta bias path level *
      accumulatedBend fast slow fold delta bias cap base path level)) / √base

def bendImbalance (fast slow : ℝ → ℝ) (fold delta bias cap base : ℝ) (path : ℝ → ℝ) :=
  ((responseIntegral fast slow fold delta bias cap base (slopeBend fast slow fold delta bias path) (-base) 0) ^ 2 -
    (responseIntegral fast slow fold delta bias cap base (slopeBend fast slow fold delta bias path) (-cap) (-base)) ^ 2) / 2

variable {Index : Type*} {along : Filter Index} {fast slow path : ℝ → ℝ}
  {fold height lower upper delta bias cap base eta : ℝ}
  {deltas biases bases caps : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem correction_split {price change central bend integral peak start : ℝ} (positive : 0 < base) :
    price * (start / √base) - (price - central * bend) * (integral / √base) -
      delta * √base * (change * (peak / base)) =
    (price * (start - integral) - delta * change * peak + central * (bend * integral)) / √base := by
  have root := Real.sqrt_pos_of_pos positive
  field_simp
  rw [Real.sq_sqrt positive.le]
  ring

theorem Crossing.correction_integral (arc : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap) :
    responseIntegral fast slow fold delta bias cap base (correctionWeight fast slow fold delta bias cap base path)
      (-cap) 0 = (responseIntegral fast slow fold delta bias cap base
        (responseChange fast slow fold delta bias cap base path (priceMarginal slow fold delta bias)) (-cap) 0 +
      deriv (density slow 0) fold * bendImbalance fast slow fold delta bias cap base path) / √base := by
  let peak := sensitivity fast slow fold delta bias cap base
  let bend := slopeBend fast slow fold delta bias path
  let accum := accumulatedBend fast slow fold delta bias cap base path
  let coeff := deriv (density slow 0) fold
  let change := responseChange fast slow fold delta bias cap base path (priceMarginal slow fold delta bias)
  have order := neg_nonpos.mpr box.nonneg
  have start : -base ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  have reg := box.marginal_weight control
  have cont := arc.sensitivity_continuous box shape control valid
  have sum := arc.bend_regular box shape control valid
  have first : ContinuousOn change (Icc (-cap) 0) :=
    ((reg.along arc).fun_mul (continuousOn_const.sub sum)).sub ((reg.partial_reg.along arc).fun_mul cont)
  have second : ContinuousOn (fun time => bend time * peak time) (Icc (-cap) 0) :=
    ((box.slope_weight shape control).partial_reg.partial_reg.along arc).fun_mul cont
  have square : (∫ time in (-cap)..0, (bend time * peak time) * accum time) =
      bendImbalance fast slow fold delta bias cap base path := primitive_square second start
  have eq (time : ℝ) : correctionWeight fast slow fold delta bias cap base path time * peak time =
      (change time * peak time + coeff * (bend time * peak time * accum time)) / √base := by
    change (change time + coeff * (bend time * accum time)) / √base * peak time = _
    ring
  change (∫ time in (-cap)..0, correctionWeight fast slow fold delta bias cap base path time * peak time) = _
  simp_rw [eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((first.fun_mul cont).intervalIntegrable_of_Icc order)
    (((continuousOn_const (c := coeff)).fun_mul (second.fun_mul sum)).intervalIntegrable_of_Icc order),
    intervalIntegral.integral_const_mul, square]
  rfl

namespace Entrance
variable (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
include entrance shape control units

theorem correction_test : TestWeight along bases caps
    (fun idx => correctionWeight fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx) (paths idx)) 0 := by
  have price := entrance.physical_test shape control units (price_regular control)
  have change := entrance.physical_test shape control units (priceBend_regular control)
  have central := TestWeight.of_limit (along := along) bases caps
    (tendsto_const_nhds (x := priceSlope slow ((0, height), fold)))
  have cancel := price.sub (central.mul (entrance.slope_test shape control units))
  rw [mul_one, sub_self] at cancel
  have first := price.mul (TestWeight.of_limit bases caps (entrance.escape.start_limit units))
  have mid := cancel.zero_mul_bounded (entrance.bend_bound shape control units) entrance.escape
  have last := (TestWeight.of_limit bases caps entrance.escape.widthSmall).zero_mul_bounded
    (change.envelope.mul (entrance.peak_bound shape control)) entrance.escape
  have result := (first.sub mid).sub last
  rw [mul_zero, sub_zero, sub_zero] at result
  apply result.congr
  filter_upwards [entrance.escape.interior] with idx valid
  funext level
  have chain : deriv (priceMarginal slow fold (deltas idx) (biases idx) level) = fun coord =>
      deltas idx * deriv (deriv (density slow (biases idx))) (fold + deltas idx * coord) :=
    scale_chain (deriv (density slow (biases idx))) fold (deltas idx)
  simp only [priceSlope, sample, priceBend, correctionWeight, responseChange, chain, priceMarginal]
  exact correction_split valid.1

theorem imbalance_limit : Tendsto (fun idx => bendImbalance fast slow fold (deltas idx) (biases idx) (caps idx)
    (bases idx) (paths idx) / bases idx) along (𝓝 0) := by
  obtain ⟨before, after⟩ := entrance.half_averages shape control units (entrance.slope_test shape control units)
  have result := ((after.pow 2).sub (before.pow 2)).div_const 2
  rw [sub_self, zero_div] at result
  refine result.congr' ?_
  filter_upwards [entrance.escape.interior] with idx valid
  simp only [div_pow, Real.sq_sqrt valid.1.le, bendImbalance]
  ring

end Entrance
end LongestPeriod.Passage
