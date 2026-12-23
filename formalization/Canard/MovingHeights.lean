module

public import Canard.GraphLimits

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Competitor

def affineLevel (start stop param : ℝ) := start + (stop - start) * param

variable {start stop param size : ℝ}

theorem affine_mem (ordered : start ≤ stop) (mem : param ∈ Icc 0 1) : affineLevel start stop param ∈ Icc start stop := by
  unfold affineLevel
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ordered) mem.1),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr ordered) mem.2]⟩

theorem affine_interior (ordered : start < stop) (mem : param ∈ Ioo 0 1) : affineLevel start stop param ∈ Ioo start stop := by
  unfold affineLevel
  exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ordered) mem.1),
    by linarith [mul_lt_of_lt_one_right (sub_pos.mpr ordered) mem.2]⟩

theorem affine_integral (start stop : ℝ) (func : ℝ → ℝ) :
    (stop - start) * (∫ param in (0 : ℝ)..1, func (affineLevel start stop param)) = ∫ point in start..stop, func point := by
  have eq := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun value => func (start + value)) (stop - start)
  simpa only [affineLevel, mul_zero, mul_one, intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel] using eq

theorem moving_heights {Index : Type*} {along : Filter Index} [along.IsCountablyGenerated]
    {starts stops : Index → ℝ} {reads : Index → ℝ → ℝ} {limit : ℝ → ℝ}
    (left : Tendsto starts along (𝓝 start)) (right : Tendsto stops along (𝓝 stop)) (order : start ≤ stop)
    (good : ∀ᶠ idx in along, starts idx ≤ stops idx ∧ ContinuousOn (reads idx) (Icc (starts idx) (stops idx)) ∧
      ∀ point ∈ Icc (starts idx) (stops idx), |reads idx point| ≤ size)
    (values : ∀ point ∈ Ioo start stop, ∀ points : Index → ℝ, Tendsto points along (𝓝 point) →
      Tendsto (fun idx => reads idx (points idx)) along (𝓝 (limit point))) :
    Tendsto (fun idx => ∫ point in starts idx..stops idx, reads idx point) along
      (𝓝 (∫ point in start..stop, limit point)) := by
  rcases order.eq_or_lt with same | strictly
  · subst stop
    rw [intervalIntegral.integral_same]
    have vanish : Tendsto (fun idx => size * |stops idx - starts idx|) along (𝓝 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using (right.sub left).abs.const_mul size
    refine squeeze_zero_norm' ?_ vanish
    filter_upwards [good] with idx data
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun point mem => ?_
    rw [Real.norm_eq_abs]
    exact data.2.2 point (uIcc_subset_Icc (left_mem_Icc.mpr data.1) (right_mem_Icc.mpr data.1) (uIoc_subset_uIcc mem))
  let family := fun idx param => reads idx (affineLevel (starts idx) (stops idx) param)
  have converges : Tendsto (fun idx => ∫ param in (0 : ℝ)..1, family idx param) along
      (𝓝 (∫ param in (0 : ℝ)..1, limit (affineLevel start stop param))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => size) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [good] with idx data
      have cont : Continuous (affineLevel (starts idx) (stops idx)) := by unfold affineLevel; fun_prop
      exact (data.2.1.comp cont.continuousOn (fun _ mem => affine_mem data.1
        (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) (uIoc_subset_uIcc mem)))).aestronglyMeasurable
          measurableSet_uIoc
    · filter_upwards [good] with idx data
      refine Eventually.of_forall fun point mem => ?_
      rw [Real.norm_eq_abs]
      exact data.2.2 _ (affine_mem data.1 (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) (uIoc_subset_uIcc mem)))
    rw [uIoc_of_le zero_le_one]
    filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)] with param eq
    intro here
    exact values _ (affine_interior strictly (show param ∈ Ioo 0 1 from eq.mpr here)) _
      (left.add ((right.sub left).mul_const param))
  simpa only [family, affine_integral] using (right.sub left).mul converges

end LongestPeriod.Competitor
