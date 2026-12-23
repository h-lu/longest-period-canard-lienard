module

public import Canard.MovingHeights
public import Canard.Gaps

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Competitor

def capped (width value : ℝ) := value / max (width ^ 2) (value ^ 2)

def fee (slow : ℝ → ℝ) (width bias : ℝ) (graph : ℝ → ℝ) (level : ℝ) := capped width (bias - slow (graph level))

def part (slow : ℝ → ℝ) (width bias : ℝ) (graph : ℝ → ℝ) (start stop : ℝ) :=
  ∫ level in start..stop, fee slow width bias graph level

variable {width value bias start stop : ℝ} {slow graph : ℝ → ℝ}

theorem capped_continuous (positive : 0 < width) : Continuous (capped width) := by
  unfold capped
  exact continuous_id.div (continuous_const.max (continuous_id.pow 2))
    (fun _ => (lt_max_of_lt_left (pow_pos positive 2)).ne')

theorem capped_eq (positive : 0 < width) (outside : width ≤ |value|) : capped width value = value⁻¹ := by
  have nonzero := abs_pos.mp (positive.trans_le outside)
  rw [capped, max_eq_right (sq_le_sq.mpr (by rwa [abs_of_pos positive]))]
  field_simp

theorem capped_bound (positive : 0 < width) (value : ℝ) : |capped width value| ≤ width⁻¹ := by
  rcases le_total width |value| with outside | inside
  · rw [capped_eq positive outside, abs_inv]
    exact (inv_le_inv₀ (positive.trans_le outside) positive).mpr outside
  have small : value ^ 2 ≤ width ^ 2 := sq_le_sq.mpr (inside.trans (le_abs_self _))
  rw [capped, max_eq_left small, abs_div, abs_of_pos (pow_pos positive 2), div_le_iff₀ (pow_pos positive 2)]
  exact inside.trans_eq (by field_simp)

theorem capped_dominated (positive : 0 < width) (value : ℝ) : |capped width value| ≤ |value⁻¹| := by
  by_cases zero : value = 0
  · simp [capped, zero]
  rcases le_total width |value| with outside | inside
  · exact le_of_eq (congrArg abs (capped_eq positive outside))
  rw [abs_inv]
  exact (capped_bound positive _).trans ((inv_le_inv₀ positive (abs_pos.mpr zero)).mpr inside)

theorem capped_product (positive : 0 < width) (value : ℝ) : capped width value * value ∈ Icc 0 1 := by
  have high : 0 < max (width ^ 2) (value ^ 2) := lt_max_of_lt_left (pow_pos positive 2)
  rw [capped, div_mul_eq_mul_div, ← sq]
  exact ⟨div_nonneg (sq_nonneg _) high.le, (div_le_iff₀ high).mpr (by rw [one_mul]; exact le_max_right _ _)⟩

theorem capped_limit (value : ℝ) : Tendsto (fun width => capped width value) (𝓝[>] 0) (𝓝 value⁻¹) := by
  by_cases zero : value = 0
  · simp [capped, zero]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr zero))]
    with width positive small
  exact (capped_eq positive (show width < |value| from small).le).symm

theorem fee_continuous {domain : Set ℝ} (positive : 0 < width) (cont : Continuous slow)
    (regular : ContinuousOn graph domain) (bias : ℝ) : ContinuousOn (fee slow width bias graph) domain :=
  (capped_continuous positive).comp_continuousOn (continuousOn_const.sub (cont.comp_continuousOn regular))

theorem part_limit (cont : Continuous slow) (order : start ≤ stop) (regular : ContinuousOn graph (Icc start stop))
    (integrable : IntervalIntegrable (fun level => density slow bias (graph level)) volume start stop) :
    Tendsto (fun width => part slow width bias graph start stop) (𝓝[>] 0)
      (𝓝 (∫ level in start..stop, density slow bias (graph level))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := fun width => fee slow width bias graph)
    (fun level => |density slow bias (graph level)|) ?_ ?_ integrable.abs ?_
  · filter_upwards [self_mem_nhdsWithin] with width positive
    rw [uIoc_of_le order]
    exact ((fee_continuous positive cont regular bias).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with width positive
    exact Eventually.of_forall fun level _ => by rw [Real.norm_eq_abs]; exact capped_dominated positive _
  exact Eventually.of_forall fun level _ => capped_limit _

theorem moving_part {Index : Type*} {along : Filter Index} [along.IsCountablyGenerated]
    {starts stops biases : Index → ℝ} {reads : Index → ℝ → ℝ} (positive : 0 < width)
    (cont : Continuous slow) (parameter : Tendsto biases along (𝓝 bias))
    (left : Tendsto starts along (𝓝 start)) (right : Tendsto stops along (𝓝 stop)) (order : start ≤ stop)
    (good : ∀ᶠ idx in along, starts idx ≤ stops idx ∧ ContinuousOn (reads idx) (Icc (starts idx) (stops idx)))
    (values : ∀ point ∈ Ioo start stop, ∀ points : Index → ℝ, Tendsto points along (𝓝 point) →
      Tendsto (fun idx => reads idx (points idx)) along (𝓝 (graph point))) :
    Tendsto (fun idx => part slow width (biases idx) (reads idx) (starts idx) (stops idx)) along
      (𝓝 (part slow width bias graph start stop)) := by
  refine moving_heights (reads := fun idx => fee slow width (biases idx) (reads idx))
    (size := width⁻¹) left right order ?_ ?_
  · filter_upwards [good] with idx ready
    exact ⟨ready.1, fee_continuous positive cont ready.2 _, fun _ _ => capped_bound positive _⟩
  intro point here points sampled
  exact ((capped_continuous positive).tendsto _).comp (parameter.sub ((cont.tendsto _).comp (values _ here points sampled)))

end LongestPeriod.Competitor
