module

public import Canard.ClosedTransmission

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {func rate : ℝ → ℝ → ℝ} {cap label base start stop size : ℝ}

theorem parameter_integral
    (regular : ∀ᶠ point in 𝓝 base, ContinuousOn (func point) (uIcc start stop))
    (diff : ∀ level ∈ uIcc start stop, DifferentiableAt ℝ (fun point => func point level) base)
    (bound : ∀ᶠ point in 𝓝 base, ∀ level ∈ uIcc start stop,
      |func point level - func base level| ≤ size * |point - base|) :
    HasDerivAt (fun point => ∫ level in start..stop, func point level)
      (∫ level in start..stop, deriv (fun point => func point level) base) base := by
  let quot := fun point level => (func point level - func base level) / (point - base)
  have center := regular.self_of_nhds
  have near := regular.filter_mono (nhdsWithin_le_nhds (s := {base}ᶜ))
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr' ?_ (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := quot)
    (fun _ => size) ?_ ?_ intervalIntegrable_const ?_)
  · filter_upwards [near] with point cont
    rw [slope_def_field]
    unfold quot
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub cont.intervalIntegrable center.intervalIntegrable]
  · filter_upwards [near] with point cont
    exact ((((cont.sub center).div_const _).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
  · filter_upwards [bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with point estimate ne
    refine Eventually.of_forall fun level inside => ?_
    unfold quot
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))]
    exact estimate _ (uIoc_subset_uIcc inside)
  · refine Eventually.of_forall fun level inside => ?_
    have result := (diff level (uIoc_subset_uIcc inside)).hasDerivAt.tendsto_slope
    exact result.congr fun point => slope_def_field _ _ _

theorem StripFamily.change_bound (family : StripFamily cap func rate) :
    ∃ large, ∀ first ∈ Ioo 0 cap, ∀ last ∈ Ioo 0 cap, ∀ level ∈ Icc (-cap) 0,
      |func first level - func last level| ≤ large * |first - last| := by
  obtain ⟨large, bound⟩ := family.bound
  refine ⟨large, ?_⟩
  intro first left last right level mem
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine (convex_Ioo (0 : ℝ) cap).norm_image_sub_le_of_norm_deriv_le (f := fun point => func point level)
    (fun _ here => (family.diff _ here level mem).differentiableAt) ?_ right left
  intro point here
  rw [(family.diff _ here level mem).deriv]
  exact bound point here level mem

variable {fast slow biases : ℝ → ℝ} {fold height lower upper eta delta : ℝ}

def shotPrice (fast slow : ℝ → ℝ) (fold delta cap : ℝ) (biases : ℝ → ℝ) (label level : ℝ) :=
  density slow (biases label) (fold + delta * shot fast slow fold delta cap (label, biases label) level)

theorem price_differentiable (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (near : ∀ᶠ bias in 𝓝 (biases base), StripData fast slow fold eta delta bias cap)
    (valid : base ∈ Ioo 0 cap) (reg : DifferentiableAt ℝ biases base)
    {level : ℝ} (mem : level ∈ Icc (-cap) 0) :
    DifferentiableAt ℝ (fun label => shotPrice fast slow fold delta cap biases label level) base := by
  have box := near.self_of_nhds.box
  have arc := shot_spec shape control box (Ioo_subset_Icc_self valid)
  have smooth := arc.shot_smooth shape control (near.mono fun _ strip => strip.box) valid (depth_mem_of_level mem)
  rw [neg_neg] at smooth
  have motion := (smooth.differentiableAt (by simp)).comp base (f := fun label => (label, biases label))
    (differentiableAt_id.prodMk reg)
  have drift := (contDiff_infty_iff_deriv.mp control.smooth).1
  exact (reg.sub (drift.differentiableAt.comp base ((motion.const_mul delta).const_add fold))).inv
    (arc.regular box mem).ne'

end LongestPeriod.Passage
