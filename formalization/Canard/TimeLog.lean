module

public import Canard.TimeTail

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage

def timeAllowance (factor mark radius pole before after : ℝ) :=
  before * (pole + 1) + after * (pole + 1 + 4 * radius) + |factor * (Real.log radius - Real.log mark)|

variable {fast slow reference weight path : ℝ → ℝ} {fold height lower upper radius pole cut delta bias initial stop hit
  size budget before after : ℝ}
  {Index : Type*} {along : Filter Index} {deltas biases initials stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

namespace MarkedExit
variable (data : MarkedExit fast slow reference fold radius pole cut delta bias initial stop hit size budget path)
include data

theorem head_time (control : H2 slow fold lower upper) (reg : Continuous weight) (nonneg : 0 ≤ before)
    (estimate : ∀ ⦃delta bias coord⦄, 0 < delta → |bias| ≤ delta → |coord| ≤ size → |delta * coord| ≤ radius →
      1 / 2 ≤ speed slow fold (inner delta bias) coord →
      |weighted slow weight bias (fold + delta * coord) - weight fold| ≤ before * delta) :
    |(∫ time in (0 : ℝ)..hit, integrand slow weight fold delta bias path time) - weight fold * hit| ≤
      before * (pole + 1) * delta := by
  have sub : Icc 0 hit ⊆ Icc 0 stop := Icc_subset_Icc_right data.inside.2.le
  have cont := ((data.price_cont control reg).mono sub).intervalIntegrable_of_Icc (μ := volume) data.inside.1.le
  have bound (time : ℝ) (mem : time ∈ Icc 0 hit) :
      |integrand slow weight fold delta bias path time - weight fold| ≤ before * delta :=
    estimate data.width data.small (data.headBound _ mem) (data.offset (sub mem))
      (data.box.drift _ (data.arc.bounded (sub mem))).1
  have result := abs_uniform_integral data.inside.1.le bound
  rw [intervalIntegral.integral_sub cont intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm hit] at result
  rw [mul_right_comm before]
  exact result.trans (mul_le_mul_of_nonneg_left (data.inside.2.le.trans data.short) (mul_nonneg nonneg data.width.le))

theorem time_log (shape : H1 fast fold height) (control : H2 slow fold lower upper) (reg : Continuous weight)
    (early : 0 ≤ before) (late : 0 ≤ after)
    (front : ∀ ⦃delta bias coord⦄, 0 < delta → |bias| ≤ delta → |coord| ≤ size → |delta * coord| ≤ radius →
      1 / 2 ≤ speed slow fold (inner delta bias) coord →
      |weighted slow weight bias (fold + delta * coord) - weight fold| ≤ before * delta)
    (back : ∀ ⦃level coord⦄, ExitPoint slow fold radius delta bias (pole + 1) level coord →
      |timeRate fast slow weight fold delta bias level coord| ≤ after * delta * (1 + delta * coord ^ 2)) :
    |(∫ time in (0 : ℝ)..stop, integrand slow weight fold delta bias path time) - weight fold * stop -
      2 * deriv (weighted slow weight 0) fold * delta * logWidth delta| ≤
      timeAllowance (2 * deriv (weighted slow weight 0) fold) (reference cut) radius pole before after * delta := by
  have first := data.head_time control reg early front
  have last := data.tail_time shape control reg late back
  have cont := data.price_cont control reg
  have width := data.width
  have constant : |2 * deriv (weighted slow weight 0) fold * (Real.log radius - Real.log (reference cut)) * delta| ≤
      |2 * deriv (weighted slow weight 0) fold * (Real.log radius - Real.log (reference cut))| * delta := by
    rw [abs_mul, abs_of_pos width]
  rw [data.arc.last, data.value, Real.log_div data.positive.ne' width.ne'] at last
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cont.mono (Icc_subset_Icc_right data.inside.2.le)).intervalIntegrable_of_Icc data.inside.1.le)
    ((cont.mono data.tail_sub).intervalIntegrable_of_Icc data.inside.2.le), timeAllowance, logWidth, Real.log_inv]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp first, abs_le.mp last, abs_le.mp constant])

end MarkedExit

theorem ExitFamily.time_log (family : ExitFamily along fast slow fold deltas biases
    (fun idx => radius / deltas idx) initials stops paths) (positive : 0 < radius)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (reg : ContDiff ℝ ∞ weight) (model : RegularPole reference pole)
    (near : (fun idx => initials idx - reference 0) =O[along] deltas) (thin : ∀ᶠ idx in along, |biases idx| ≤ deltas idx) :
    (fun idx => (∫ time in (0 : ℝ)..stops idx, integrand slow weight fold (deltas idx) (biases idx) (paths idx) time) -
      weight fold * stops idx - 2 * deriv (weighted slow weight 0) fold * deltas idx * logWidth (deltas idx)) =O[along]
      deltas := by
  obtain ⟨cut, _, size, nonneg, budget, _, marks⟩ := family.marking positive shape control units model near thin
  obtain ⟨before, early, front⟩ := head_envelope control units reg positive.le nonneg
  obtain ⟨after, late, back⟩ := time_envelope shape control units reg positive.le (add_nonneg model.positive.le zero_le_one)
  refine IsBigO.of_bound (timeAllowance (2 * deriv (weighted slow weight 0) fold) (reference cut) radius pole before after) ?_
  filter_upwards [marks] with idx mark
  obtain ⟨hit, data⟩ := mark
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos data.width]
  exact data.time_log shape control reg.continuous early late front (fun _ _ point => back point)

end LongestPeriod.Passage
