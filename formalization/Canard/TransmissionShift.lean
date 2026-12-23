module

public import Canard.SampleResponse

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

variable {fast slow path other : ℝ → ℝ} {fold height lower upper eta delta bias target base cap level small large : ℝ}

theorem linearRate_scaled (shape : H1 fast fold height) (pos : 0 < delta)
    (slow path : ℝ → ℝ) (bias level : ℝ) :
    linearRate fast slow fold delta bias path level =
      slopeGradient fast slow (sample fold height delta bias path level) / delta := by
  rw [linearRate, slope_scale shape pos, deriv_div_const, scale_chain, slopeGradient, sample]
  dsimp only
  field_simp

namespace StripData
variable (strip : StripData fast slow fold eta delta bias cap) (arc : Crossing fast slow fold delta bias cap base path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap)
include strip arc shape control valid

theorem log_scaled : delta ^ 3 * logTransmission fast slow fold delta bias cap base =
    delta ^ 3 * (Real.log base - logDrift slow (sample fold height delta bias path (-base))) +
      sampleCost (slopeGradient fast slow) fold height delta bias path (-base) 0 := by
  have good : 0 < bias - slow fold := by
    simpa [driftAt, arc.initial, speed, inner] using arc.drift_pos strip.box arc.whereAt
  rw [logTransmission, arc.sensitivity_formula strip.box shape control valid
    (right_mem_Icc.mpr (neg_nonpos.mpr strip.box.nonneg)), Real.log_mul (div_pos valid.1 good).ne'
    (Real.exp_pos _).ne', Real.log_div valid.1.ne' good.ne', Real.log_exp, mul_add, sampleCost]
  simp_rw [linearRate_scaled shape strip.pos, intervalIntegral.integral_div]
  have same : logDrift slow (sample fold height delta bias path (-base)) = Real.log (bias - slow fold) := by
    simp [sample, logDrift, arc.initial]
  rw [same]
  have pos := strip.pos
  field_simp

theorem log_change (second : StripData fast slow fold eta delta target cap)
    (next : Crossing fast slow fold delta target cap base other) (short : delta ≤ 1)
    (first : SampleControl slow fold height eta (logDrift slow) small)
    (last : SampleControl slow fold height eta (slopeGradient fast slow) large) :
    |logTransmission fast slow fold delta bias cap base - logTransmission fast slow fold delta target cap base| ≤
      (small + eta * large) / delta ^ 3 * |bias - target| := by
  have start : -base ∈ Icc (-cap) 0 := ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩
  have stop := right_mem_Icc.mpr (neg_nonpos.mpr strip.box.nonneg)
  have one := first.point_change strip arc second next shape control start
  have two := last.integral_change strip arc second next shape control start stop
  have pos := pow_pos strip.pos 3
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_comm _ (delta ^ 3), ← abs_of_pos pos,
    ← abs_mul, mul_sub, strip.log_scaled arc shape control valid, second.log_scaled next shape control valid,
    add_sub_add_comm, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ two)
  rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_pos pos, abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ strip.pos.le short)).trans one

theorem price_eq : entranceCost fast slow fold delta bias cap base =
    sampleCost (priceAt slow) fold height delta bias path (-cap) 0 := by
  simp only [entranceCost, cost, integrand, weighted, one_mul, sampleCost, priceAt, sample]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (neg_nonpos.mpr strip.box.nonneg)]
  intro point mem
  dsimp only
  rw [arc.shot_eq strip.box shape control valid mem]

theorem price_change (second : StripData fast slow fold eta delta target cap)
    (next : Crossing fast slow fold delta target cap base other)
    (test : SampleControl slow fold height eta (priceAt slow) large) :
    |entranceCost fast slow fold delta bias cap base - entranceCost fast slow fold delta target cap base| ≤
      eta * large * |bias - target| := by
  rw [strip.price_eq arc shape control valid, second.price_eq next shape control valid]
  have le := neg_nonpos.mpr strip.box.nonneg
  exact test.integral_change strip arc second next shape control (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)

end StripData

namespace Crossing
variable (arc : Crossing fast slow fold delta bias cap base path) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (boxes : ∀ᶠ param in 𝓝 bias, FoldBox fast slow fold delta param cap)
    (valid : base ∈ Ioo 0 cap)
include arc shape control boxes valid

theorem sensitivity_smooth (mem : level ∈ Icc (-cap) 0) :
    ContDiffAt ℝ ∞ (fun pair : Plane => sensitivity fast slow fold delta pair.2 cap pair.1 level) (base, bias) := by
  have smooth := arc.shot_smooth shape control boxes valid (depth_mem_of_level mem)
  rw [neg_neg] at smooth
  have swap : ContDiffAt ℝ ∞ (fun pair : Plane => shot fast slow fold delta cap (pair.2, pair.1) level)
      (bias, base) := smooth.comp (bias, base) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)
  have partialReg := partial_smooth (func := fun param label => shot fast slow fold delta cap (label, param) level) swap
  exact (partialReg.comp (base, bias) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)).neg

theorem log_smooth : ContDiffAt ℝ ∞ (fun pair : Plane => logTransmission fast slow fold delta pair.2 cap pair.1)
    (base, bias) := by
  have box := boxes.self_of_nhds
  have mem := right_mem_Icc.mpr (neg_nonpos.mpr box.nonneg)
  apply (arc.sensitivity_smooth shape control boxes valid mem).log
  have good : 0 < bias - slow fold := by
    simpa [driftAt, arc.initial, speed, inner] using arc.drift_pos box arc.whereAt
  dsimp only
  rw [arc.sensitivity_formula box shape control valid mem]
  exact (mul_pos (div_pos valid.1 good) (Real.exp_pos _)).ne'

end Crossing
end LongestPeriod.Passage
