module

public import Canard.AiryBasis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Airy.Principal

variable (sol : Principal)

theorem value_anti : AntitoneOn sol.value (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici ..) sol.equation.continuous.continuousOn
    (fun point _ => (sol.equation.first point).hasDerivWithinAt)
    (fun point member => (sol.decreasing point (interior_subset member)).le)

theorem rate_mono : MonotoneOn sol.slope (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ..) sol.equation.slope_continuous.continuousOn
    (fun point _ => (sol.equation.second point).hasDerivWithinAt)
    (fun point member => mul_nonneg (interior_subset member) (sol.positive point (interior_subset member)).le)

theorem slope_bound {point : ℝ} (positive : 0 < point) : -1 / point ≤ sol.slope point := by
  obtain ⟨arg, inside, eq⟩ := exists_hasDerivAt_eq_slope sol.value sol.slope positive
    sol.equation.continuous.continuousOn (fun arg _ => sol.equation.first arg)
  refine le_trans ?_ (sol.rate_mono inside.1.le positive.le inside.2.le)
  rw [eq, sol.unit, sub_zero, div_le_div_iff_of_pos_right positive]
  linarith [sol.positive point positive.le]

theorem value_bound {point : ℝ} (greater : 1 < point) :
    point * sol.value point ≤ 1 - sol.slope 1 := by
  obtain ⟨arg, inside, eq⟩ := exists_hasDerivAt_eq_slope sol.slope (fun arg => arg * sol.value arg)
    greater sol.equation.slope_continuous.continuousOn (fun arg _ => sol.equation.second arg)
  have pos := zero_lt_one.trans greater
  have middle := zero_lt_one.trans inside.1
  have lower : sol.value point ≤ arg * sol.value arg :=
    (sol.value_anti middle.le pos.le inside.2.le).trans
      (le_mul_of_one_le_left (sol.positive arg middle.le).le inside.1.le)
  have upper := sol.value_anti (mem_Ici.mpr le_rfl) pos.le pos.le
  rw [sol.unit] at upper
  rw [eq, le_div_iff₀ (sub_pos.mpr greater)] at lower
  nlinarith only [lower, upper, sol.decreasing point pos.le]

theorem tends_zero : Tendsto sol.value atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.const_div_atTop (1 - sol.slope 1)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with point nonneg using (sol.positive _ nonneg).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with point greater
    rw [id_eq, le_div_iff₀ (zero_lt_one.trans greater), mul_comm]
    exact sol.value_bound greater

theorem slope_zero : Tendsto sol.slope atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_id.const_div_atTop (-1 : ℝ))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with point pos using sol.slope_bound pos
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with point nonneg using (sol.decreasing _ nonneg).le

theorem proportional {value slope : ℝ → ℝ} (eq : Equation value slope)
    (decay : Tendsto value atTop (𝓝 0)) : ∀ point, value point = value 0 * sol.value point := by
  obtain ⟨basis⟩ := basis_exists
  let factor := slope 0 - sol.slope 0 * value 0
  have relation (point : ℝ) : value point - value 0 * sol.value point = factor * basis.second point := by
    have first := sol.equation.wronskian basis.eqSecond point 0
    have second := eq.wronskian basis.eqSecond point 0
    have third := sol.equation.wronskian eq point 0
    rw [sol.unit, basis.secondRateAt, basis.secondAt] at first
    rw [basis.secondRateAt, basis.secondAt] at second
    rw [sol.unit] at third
    unfold factor
    linear_combination sol.value point * second - value point * first + basis.second point * third
  have limit : Tendsto (fun point => factor * basis.second point) atTop (𝓝 0) := by
    simpa only [zero_sub, mul_zero, neg_zero] using
      (decay.sub (sol.tends_zero.const_mul (value 0))).congr (fun point => relation point)
  have zero : |factor| ≤ 0 := by
    apply ge_of_tendsto (by simpa only [abs_zero] using limit.abs :
      Tendsto (fun point => |factor * basis.second point|) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with point greater
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (greater.trans
      ((basis.second_lower point (zero_le_one.trans greater)).trans (le_abs_self _)))
  intro point
  apply sub_eq_zero.mp
  rw [relation, abs_nonpos_iff.mp zero, zero_mul]

def energy (point : ℝ) := sol.slope point ^ 2 - point * sol.value point ^ 2

theorem energy_diff (point : ℝ) : HasDerivAt sol.energy (-(sol.value point ^ 2)) point := by
  apply (((sol.equation.second point).fun_pow 2).sub ((hasDerivAt_id' point).mul
    ((sol.equation.first point).fun_pow 2))).congr_deriv
  ring

theorem energy_zero : Tendsto sol.energy atTop (𝓝 0) := by
  have product : Tendsto (fun point => point * sol.value point ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun point => (1 - sol.slope 1) * sol.value point) atTop (𝓝 0) by
        simpa using sol.tends_zero.const_mul (1 - sol.slope 1)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with point nonneg using mul_nonneg nonneg (sq_nonneg _)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with point greater
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sol.value_bound greater)
        (sol.positive point (zero_lt_one.trans greater).le).le
  unfold energy
  simpa using (sol.slope_zero.pow 2).sub product

theorem energy_nonneg (point : ℝ) : 0 ≤ sol.energy point := by
  have decreasing := antitone_of_hasDerivAt_nonpos sol.energy_diff (fun _ => neg_nonpos.mpr (sq_nonneg _))
  exact le_of_tendsto sol.energy_zero ((eventually_ge_atTop point).mono fun _ greater => decreasing greater)

theorem rate_lower {point : ℝ} (nonneg : 0 ≤ point) : √point ≤ -sol.slope point / sol.value point := by
  have pos := sol.positive point nonneg
  have neg := sol.decreasing point nonneg
  rw [Real.sqrt_le_left (div_nonneg (neg_nonneg.mpr neg.le) pos.le), div_pow, neg_sq,
    le_div_iff₀ (sq_pos_of_pos pos)]
  exact sub_nonneg.mp (sol.energy_nonneg point)

theorem energy_upper {point : ℝ} (greater : 1 ≤ point) : sol.energy point ≤ sol.value point ^ 2 := by
  let gap := fun arg => sol.energy arg - sol.value arg ^ 2
  have diff (arg : ℝ) : HasDerivAt gap (-(sol.value arg ^ 2) - 2 * sol.value arg * sol.slope arg) arg := by
    apply ((sol.energy_diff arg).sub ((sol.equation.first arg).fun_pow 2)).congr_deriv
    ring
  have continuous : Continuous gap := continuous_iff_continuousAt.mpr fun arg => (diff arg).continuousAt
  have mono : MonotoneOn gap (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ..) continuous.continuousOn
      (fun arg _ => (diff arg).hasDerivWithinAt) ?_
    intro arg inside
    have above : 1 ≤ arg := interior_subset inside
    have nonneg := zero_le_one.trans above
    have root : 1 ≤ √arg := Real.le_sqrt_of_sq_le (by simpa using above)
    have pos := sol.positive arg nonneg
    have estimate := (le_div_iff₀ pos).mp (root.trans (sol.rate_lower nonneg))
    nlinarith only [mul_le_mul_of_nonneg_left estimate pos.le, sq_nonneg (sol.value arg)]
  have limit : Tendsto gap atTop (𝓝 0) := by simpa using sol.energy_zero.sub (sol.tends_zero.pow 2)
  exact sub_nonpos.mp (ge_of_tendsto limit ((eventually_ge_atTop point).mono
    fun _ later => mono greater (greater.trans later) later))

theorem rate_upper {point : ℝ} (greater : 1 ≤ point) : -sol.slope point / sol.value point ≤ √(point + 1) := by
  have pos := sol.positive point (zero_le_one.trans greater)
  have estimate := sol.energy_upper greater
  unfold energy at estimate
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, neg_sq, div_le_iff₀ (sq_pos_of_pos pos)]
  linarith

end LongestPeriod.Airy.Principal
