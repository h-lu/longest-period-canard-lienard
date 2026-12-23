module

public import Canard.MarkedExit

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

def headOffset (factor mark budget : ℝ) := budget + |factor * Real.log mark|

def heightAllowance (factor mark radius pole budget charge : ℝ) :=
  headOffset factor mark budget + (charge + 1) * (pole + 1 + 4 * radius) + 2 / radius + |factor * Real.log radius|

variable {fast slow reference path : ℝ → ℝ} {fold height lower upper radius pole cut delta bias initial stop hit size budget charge : ℝ}
  {Index : Type*} {along : Filter Index} {deltas biases initials stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

namespace MarkedExit
variable (data : MarkedExit fast slow reference fold radius pole cut delta bias initial stop hit size budget path)
include data

theorem initial_offset :
    |heightOffset fast slow fold delta hit (path hit) (poleHeight reference pole (path hit))| ≤
      headOffset (foldCorrection fast slow fold) (reference cut) budget * delta := by
  rw [heightOffset, data.value, data.sectionAt.read, headOffset, add_mul, mul_right_comm _ delta]
  exact (abs_sub _ _).trans (add_le_add data.near (by rw [abs_mul, abs_of_pos data.width]))

theorem last_offset (nonneg : 0 ≤ charge) (estimate : ∀ ⦃level coord target⦄,
    ExitPoint slow fold radius delta bias (pole + 1) level coord → target ∈ Icc 0 (pole + 1) →
    |heightRate fast slow fold delta bias level coord target +
      tailDamping slow fold delta bias coord target * heightOffset fast slow fold delta level coord target| ≤
      charge * delta * (1 + delta * coord ^ 2)) :
    |heightOffset fast slow fold delta stop (path stop) (poleHeight reference pole (path stop))| ≤
      (headOffset (foldCorrection fast slow fold) (reference cut) budget +
        (charge + 1) * (pole + 1 + 4 * radius)) * delta := by
  exact data.arc.tail_bound data.box data.width (mul_div_cancel₀ radius data.width.ne')
    (Ioo_subset_Icc_self data.inside) (data.point (left_mem_Icc.mpr data.inside.2.le)).coord_pos.le data.short
    (fun _ mem => data.offset_diff mem) data.initial_offset
    (damping := fun level => tailDamping slow fold delta bias (path level) (poleHeight reference pole (path level)))
    (fun _ mem => ((data.point mem).damping_pos (data.target mem).1).le) nonneg
    (fun _ mem => estimate (data.point mem) (data.target mem))

theorem height_log (nonneg : 0 ≤ charge) (estimate : ∀ ⦃level coord target⦄,
    ExitPoint slow fold radius delta bias (pole + 1) level coord → target ∈ Icc 0 (pole + 1) →
    |heightRate fast slow fold delta bias level coord target +
      tailDamping slow fold delta bias coord target * heightOffset fast slow fold delta level coord target| ≤
      charge * delta * (1 + delta * coord ^ 2)) :
    |stop - pole - foldCorrection fast slow fold * delta * logWidth delta| ≤
      heightAllowance (foldCorrection fast slow fold) (reference cut) radius pole budget charge * delta := by
  have heightError := data.last_offset nonneg estimate
  have tail := data.sectionAt.remainder (data.mark (right_mem_Icc.mpr data.inside.2.le))
  have width := data.width
  have positive := data.positive
  rw [heightOffset, data.arc.last, Real.log_div positive.ne' width.ne'] at heightError
  rw [data.arc.last, div_div_eq_mul_div, ← div_mul_eq_mul_div] at tail
  have constant : |foldCorrection fast slow fold * Real.log radius * delta| ≤
      |foldCorrection fast slow fold * Real.log radius| * delta := by rw [abs_mul, abs_of_pos width]
  rw [heightAllowance, logWidth, Real.log_inv]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp heightError, abs_le.mp tail, abs_le.mp constant])

end MarkedExit

theorem ExitFamily.height_log (family : ExitFamily along fast slow fold deltas biases
    (fun idx => radius / deltas idx) initials stops paths) (positive : 0 < radius)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (model : RegularPole reference pole) (near : (fun idx => initials idx - reference 0) =O[along] deltas)
    (thin : ∀ᶠ idx in along, |biases idx| ≤ deltas idx) :
    (fun idx => stops idx - pole - foldCorrection fast slow fold * deltas idx * logWidth (deltas idx)) =O[along]
      deltas := by
  obtain ⟨cut, _, size, _, budget, _, marks⟩ := family.marking positive shape control units model near thin
  obtain ⟨charge, nonneg, estimate⟩ := height_envelope shape control units positive.le (add_nonneg model.positive.le zero_le_one)
  refine IsBigO.of_bound (heightAllowance (foldCorrection fast slow fold) (reference cut) radius pole budget charge) ?_
  filter_upwards [marks] with idx mark
  obtain ⟨hit, data⟩ := mark
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos data.width]
  exact data.height_log nonneg (fun _ _ _ point valid => estimate point valid)

end LongestPeriod.Passage
