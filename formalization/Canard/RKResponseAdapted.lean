module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact continuous terminal response. The kernel in this module is
formed by integrating the *actual* continuous linearized graph rate. -/
@[expose] public section
namespace LongestPeriod.RKResponseAdapted
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

def responseKernel (rate : ℝ → ℝ) (endpoint : ℝ) : ℝ :=
  Real.exp (-(∫ point in 0..endpoint, rate point))

theorem responseKernel_positive (rate : ℝ → ℝ) (endpoint : ℝ) : 0 < responseKernel rate endpoint :=
  Real.exp_pos _

theorem responseKernel_zero (rate : ℝ → ℝ) : responseKernel rate 0 = 1 := by
  simp [responseKernel]

/-- Finite variation of constants on the closed incident interval. Both
the outer height and its derivative are included: no boundary condition
at infinity is postulated. -/
theorem inward_response {cap : ℝ} {rate source path : ℝ → ℝ} (cp : 0 ≤ cap)
    (ac : ContinuousOn rate (Icc 0 cap)) (bc : ContinuousOn source (Icc 0 cap))
    (pc : ContinuousOn path (Icc 0 cap))
    (variation : ∀ point ∈ Icc 0 cap, HasDerivWithinAt path (rate point*path point+source point) (Icc 0 cap) point)
    {endpoint : ℝ} (ht : endpoint ∈ Icc 0 cap) :
    path 0 = responseKernel rate endpoint*path endpoint-∫ point in 0..endpoint, responseKernel rate point*source point := by
  let kernel := responseKernel rate
  have int (point : ℝ) (hz : point ∈ Icc 0 cap) : IntervalIntegrable rate volume 0 point :=
    (ac.mono (by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc le_rfl hz.2)).intervalIntegrable
  have kc : ContinuousOn kernel (Icc 0 cap) := by
    have ai : IntegrableOn rate (uIcc 0 cap) := by
      rw [uIcc_of_le cp]; exact ac.integrableOn_compact isCompact_Icc
    have primitive := intervalIntegral.continuousOn_primitive_interval ai
    rw [uIcc_of_le cp] at primitive
    exact Real.continuous_exp.comp_continuousOn primitive.neg
  have aopen (point : ℝ) (hz : point ∈ Ioo 0 cap) : ContinuousAt rate point :=
    ac.continuousAt (Icc_mem_nhds hz.1 hz.2)
  have kd (point : ℝ) (hz : point ∈ Ioo 0 endpoint) : HasDerivAt kernel (-rate point*kernel point) point := by
    have hh : point ∈ Ioo 0 cap := ⟨hz.1,hz.2.trans_le ht.2⟩
    have step := intervalIntegral.integral_hasDerivAt_right (int point ⟨hh.1.le,hh.2.le⟩)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo aopen point hh) (aopen point hh)
    have expDiff := (Real.hasDerivAt_exp (-(∫ time in 0..point, rate time))).comp point step.neg
    change HasDerivAt kernel (kernel point*(-rate point)) point at expDiff
    rwa [mul_comm] at expDiff
  have sub : Icc 0 endpoint ⊆ Icc 0 cap := Icc_subset_Icc le_rfl ht.2
  have prodDer (point : ℝ) (hz : point ∈ Ioo 0 endpoint) :
      HasDerivAt (fun point => kernel point*path point) (kernel point*source point) point := by
    have loc : point ∈ Icc 0 cap := sub ⟨hz.1.le,hz.2.le⟩
    have pd := (variation point loc).hasDerivAt (Icc_mem_nhds hz.1 (hz.2.trans_le ht.2))
    convert (kd point hz).mul pd using 1
    ring
  have integ : IntervalIntegrable (fun point => kernel point*source point) volume 0 endpoint := by
    rw [← uIcc_of_le ht.1] at sub
    exact ((kc.mul bc).mono sub).intervalIntegrable
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((kc.mul pc).mono sub)
    prodDer integ
  change (∫ point in 0..endpoint, kernel point*source point) = kernel endpoint*path endpoint-kernel 0*path 0 at identity
  rw [show kernel 0 = 1 from responseKernel_zero rate,one_mul] at identity
  change path 0 = kernel endpoint*path endpoint-_
  linarith only [identity]

/-- The real exponential is Lipschitz on the interval between first,second
with first constant bounding both endpoint exponentials. -/
theorem exp_endpoint_difference {first second bound : ℝ} (ha : Real.exp first ≤ bound) (hb : Real.exp second ≤ bound) :
    |Real.exp first-Real.exp second| ≤ bound*|first-second| := by
  have inside (point : ℝ) (hx : point ∈ Icc (min first second) (max first second)) : ‖Real.exp point‖ ≤ bound := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (Real.exp_le_exp.mpr hx.2).trans
    rcases le_total first second with hab | hba
    · simpa [max_eq_right hab] using hb
    · simpa [max_eq_left hba] using ha
  simpa only [Real.norm_eq_abs] using (convex_Icc (min first second) (max first second)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (f := Real.exp)
    (fun point _ => (Real.hasDerivAt_exp point).differentiableAt)
    (fun point hx => by rw [(Real.hasDerivAt_exp point).deriv]; exact inside point hx)
    (x := second) (y := first) ⟨min_le_right ..,le_max_right ..⟩ ⟨min_le_left ..,le_max_left ..⟩

end
end LongestPeriod.RKResponseAdapted
