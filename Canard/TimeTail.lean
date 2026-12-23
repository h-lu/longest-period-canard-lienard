module

public import Canard.HeightLog

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

theorem integral_with_error {func main rate roof price : ℝ → ℝ} {start stop : ℝ}
    (order : start ≤ stop) (cont : ContinuousOn func (Icc start stop))
    (diff : ∀ time ∈ Icc start stop, HasDerivAt main (rate time) time)
    (reg : ContinuousOn rate (Icc start stop))
    (above : ∀ time ∈ Icc start stop, HasDerivAt roof (price time) time)
    (good : ContinuousOn price (Icc start stop))
    (bound : ∀ time ∈ Icc start stop, |func time - rate time| ≤ price time) :
    |(∫ time in start..stop, func time) - (main stop - main start)| ≤ roof stop - roof start := by
  have sub := (uIcc_of_le order).subset
  have actual := cont.intervalIntegrable_of_Icc (μ := volume) order
  have expected := reg.intervalIntegrable_of_Icc (μ := volume) order
  have limit := good.intervalIntegrable_of_Icc (μ := volume) order
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ mem => diff _ (sub mem)) expected,
    ← intervalIntegral.integral_sub actual expected,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ mem => above _ (sub mem)) limit]
  exact (intervalIntegral.abs_integral_le_integral_abs order).trans
    (intervalIntegral.integral_mono_on order (actual.sub expected).abs limit bound)

variable {fast slow reference weight path : ℝ → ℝ} {fold height lower upper radius pole cut delta bias initial stop hit
  size budget charge : ℝ}

namespace MarkedExit
variable (data : MarkedExit fast slow reference fold radius pole cut delta bias initial stop hit size budget path)
include data

theorem price_cont (control : H2 slow fold lower upper) (reg : Continuous weight) :
    ContinuousOn (integrand slow weight fold delta bias path) (Icc 0 stop) :=
  integrand_continuous control reg (HasDerivAt.continuousOn data.arc.equation)
    (fun _ mem => (by norm_num : (0 : ℝ) < 1 / 2).trans_le (data.box.drift _ (data.arc.bounded mem)).1)

theorem velocity_cont (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContinuousOn (fun time => slope fast slow fold (inner delta bias) time (path time)) (Icc hit stop) := by
  have curve := (HasDerivAt.continuousOn data.arc.equation).mono data.tail_sub
  have valid := ContDiffOn.continuousOn (data.box.regular shape control stop)
  exact valid.comp (continuousOn_id.prodMk curve) (fun _ mem =>
    ⟨data.tail_sub mem, abs_le.mp (data.arc.bounded (data.tail_sub mem))⟩)

theorem tail_time (shape : H1 fast fold height) (control : H2 slow fold lower upper) (reg : Continuous weight)
    (nonneg : 0 ≤ charge) (estimate : ∀ ⦃level coord⦄,
      ExitPoint slow fold radius delta bias (pole + 1) level coord →
      |timeRate fast slow weight fold delta bias level coord| ≤ charge * delta * (1 + delta * coord ^ 2)) :
    |(∫ time in hit..stop, integrand slow weight fold delta bias path time) - weight fold * (stop - hit) -
      2 * deriv (weighted slow weight 0) fold * delta * (Real.log (path stop) - Real.log (path hit))| ≤
      charge * (pole + 1 + 4 * radius) * delta := by
  let factor := 2 * deriv (weighted slow weight 0) fold * delta
  let velocity := fun time => slope fast slow fold (inner delta bias) time (path time)
  let main := fun time => weight fold * time + factor * Real.log (path time)
  let rate := fun time => weight fold + factor * (velocity time / path time)
  let roof := fun time => charge * delta * (time + 4 * delta * path time)
  let price := fun time => charge * delta * (1 + 4 * delta * velocity time)
  have width := data.width
  have cont := data.velocity_cont shape control
  have curve := (HasDerivAt.continuousOn data.arc.equation).mono data.tail_sub
  have diff (time : ℝ) (mem : time ∈ Icc hit stop) : HasDerivAt main (rate time) time := by
    simpa only [mul_one] using (((hasDerivAt_id' time).const_mul (weight fold)).fun_add
      ((data.log_diff mem).const_mul factor))
  have regRate : ContinuousOn rate (Icc hit stop) := continuousOn_const.add (continuousOn_const.mul
    (cont.div₀ curve (fun _ mem => (data.point mem).coord_pos.ne')))
  have above (time : ℝ) (mem : time ∈ Icc hit stop) : HasDerivAt roof (price time) time :=
    ((hasDerivAt_id' time).fun_add ((data.arc.equation _ (data.tail_sub mem)).const_mul (4 * delta))).const_mul _
  have good : ContinuousOn price (Icc hit stop) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul cont))
  have bound (time : ℝ) (mem : time ∈ Icc hit stop) :
      |integrand slow weight fold delta bias path time - rate time| ≤ price time := by
    have low := data.box.growth (data.tail_sub mem).1 (data.arc.bounded (data.tail_sub mem))
    rw [show rate time = weight fold + factor * (velocity time / path time) from rfl, ← sub_sub]
    apply (estimate (data.point mem)).trans
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg nonneg width.le)
    dsimp only [velocity]
    linarith only [mul_le_mul_of_nonneg_left low width.le, mul_nonneg width.le (data.tail_sub mem).1]
  have approx := integral_with_error data.inside.2.le ((data.price_cont control reg).mono data.tail_sub)
    diff regRate above good bound
  have start : 0 ≤ roof hit := by
    have := data.inside.1
    have := (data.point (left_mem_Icc.mpr data.inside.2.le)).coord_pos
    unfold roof
    positivity
  have finish : roof stop ≤ charge * (pole + 1 + 4 * radius) * delta := by
    rw [show roof stop = charge * delta * (stop + 4 * delta * path stop) from rfl, data.arc.last,
      mul_assoc 4, mul_div_cancel₀ _ width.ne', mul_right_comm charge (pole + 1 + 4 * radius)]
    exact mul_le_mul_of_nonneg_left (add_le_add_left data.short _) (mul_nonneg nonneg width.le)
  refine le_trans (le_of_eq ?_) (approx.trans ((sub_le_self _ start).trans finish))
  unfold main factor
  congr 1
  ring

end MarkedExit
end LongestPeriod.Passage
