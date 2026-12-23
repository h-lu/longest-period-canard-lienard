module

public import Canard.BranchCoverage

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff
namespace LongestPeriod.Branch

def integrand (speed weight : ℝ → ℝ) (bias pos : ℝ) := weight pos / (speed pos - bias)

def integral (speed weight : ℝ → ℝ) (bias stop : ℝ) (path : ℝ → ℝ) :=
  ∫ clock in (0 : ℝ)..stop, integrand speed weight bias (path clock)

def reduced (curve speed weight : ℝ → ℝ) (cut root : ℝ) :=
  ∫ pos in cut..root, integrand speed weight 0 pos * deriv curve pos

structure Price (curve speed weight value : ℝ → ℝ) (lo hi small : ℝ) (size : ℝ≥0) : Prop where
  regular : LipschitzWith size value
  agrees : ∀ pos ∈ Icc lo hi, value (curve pos) = integrand speed weight 0 pos
  varies : ∀ bias, |bias| ≤ small → ∀ pos ∈ Icc lo hi,
    |integrand speed weight bias pos - integrand speed weight 0 pos| ≤ size * |bias|

variable {curve speed weight value path : ℝ → ℝ} {lo hi small large eps bias entry length stop cut root level : ℝ}
  {size : ℝ≥0}

theorem Box.price (box : Box curve speed lo hi small large) (regular : ContDiff ℝ 1 weight) :
    ∃ value size, Price curve speed weight value lo hi small size := by
  let domain := Icc (-small) small ×ˢ Icc lo hi
  let expr := fun pair : ℝ × ℝ => integrand speed weight pair.1 pair.2
  have smooth : ContDiffOn ℝ 1 expr domain := by
    have cont := box.regular.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    unfold expr integrand
    exact ContDiffOn.fun_div (by fun_prop) (by fun_prop) (fun _ mem => (box.speed_pos (abs_le.mpr mem.1) mem.2).ne')
  obtain ⟨bound, lip⟩ := smooth.exists_lipschitzOnWith one_ne_zero ((convex_Icc ..).prod (convex_Icc ..))
    (isCompact_Icc.prod isCompact_Icc)
  have zero : (0 : ℝ) ∈ Icc (-small) small := ⟨neg_nonpos.mpr box.positive.le, box.positive.le⟩
  let size : ℝ≥0 := ⟨max bound (bound / small), le_max_of_le_left bound.coe_nonneg⟩
  have first : (bound : ℝ) ≤ size := le_max_left ..
  have second : (bound : ℝ) / small ≤ size := le_max_right ..
  let inverse := Function.invFunOn curve (Icc lo hi)
  have cancels : LeftInvOn inverse curve (Icc lo hi) := box.mono.injOn.leftInvOn_invFunOn
  let original := integrand speed weight 0 ∘ inverse
  have levelLip : LipschitzOnWith size original (curve '' Icc lo hi) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨start, begins, rfl⟩ _ ⟨finish, ends, rfl⟩
    have point := lip.dist_le_mul (0, start) ⟨zero, begins⟩ (0, finish) ⟨zero, ends⟩
    simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, expr] at point
    simp only [original, Function.comp_apply, cancels begins, cancels ends]
    refine point.trans ?_
    rw [Real.dist_eq, Real.dist_eq]
    apply le_trans _ (mul_le_mul_of_nonneg_right second (abs_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ box.positive, mul_assoc, mul_comm |start - finish|]
    exact mul_le_mul_of_nonneg_left (secant_lower box.diff box.slopes ends begins) bound.coe_nonneg
  obtain ⟨value, continuous, same⟩ := levelLip.extend_real
  refine ⟨value, size, continuous, ?_, ?_⟩
  · intro pos mem
    rw [← same (mem_image_of_mem _ mem)]
    simp only [original, Function.comp_apply, cancels mem]
  · intro bias tiny pos inside
    have point := lip.dist_le_mul (bias, pos) ⟨abs_le.mp tiny, inside⟩ (0, pos) ⟨zero, inside⟩
    simp only [expr, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at point
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at point
    exact point.trans (mul_le_mul_of_nonneg_right first (abs_nonneg _))

theorem Price.error (price : Price curve speed weight value lo hi small size) (tiny : |bias| ≤ small)
    {pos : ℝ} (mem : pos ∈ Icc lo hi) (level : ℝ) :
    |integrand speed weight bias pos - value level| ≤ size * (|bias| + |curve pos - level|) := by
  have estimate := price.regular.dist_le_mul (curve pos) level
  rw [Real.dist_eq, Real.dist_eq, price.agrees _ mem] at estimate
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (price.varies _ tiny _ mem) estimate)

theorem Price.reduced_eq (price : Price curve speed weight value lo hi small size)
    (strip : Strip curve speed lo hi) (first : cut ∈ Icc lo hi) (last : root ∈ Icc lo hi) :
    reduced curve speed weight cut root = ∫ height in curve cut..curve root, value height := by
  have diff := (contDiff_infty_iff_deriv.mp strip.smooth).2.continuous
  rw [reduced, ← intervalIntegral.integral_comp_mul_deriv (f := curve) (f' := deriv curve)
    (fun pos _ => (strip.diff pos).hasDerivAt) diff.continuousOn price.regular.continuous]
  apply intervalIntegral.integral_congr
  intro pos mem
  simp only [Function.comp_apply, price.agrees _ (uIcc_subset_Icc first last mem)]

theorem integral_time (speed path : ℝ → ℝ) (eps bias stop : ℝ) (positive : 0 < eps) :
    eps * time speed eps bias stop path = integral speed (fun _ => 1) bias stop path := by
  rw [time, integral, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ => by
    rw [integrand, mul_inv, ← mul_assoc, mul_inv_cancel₀ positive.ne', one_mul, one_div]

theorem Track.gap_mass (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (pos : 0 < eps) (tiny : |bias| ≤ small) :
    (∫ clock in (0 : ℝ)..length, |gap curve entry path clock|) ≤
      (curve hi - curve lo + length) * (eps / decay small large) := by
  have regular : ContinuousOn (gap curve entry path) (Icc 0 length) := by
    unfold gap
    exact (box.smooth.continuous.comp_continuousOn track.continuous).sub (continuousOn_const.sub continuousOn_id)
  have exponential : Continuous (fun clock => Real.exp (-(decay small large / eps * clock))) := by fun_prop
  have size := track.gap_bound box.toStrip (left_mem_Icc.mpr track.length_nonneg)
  have bound := Inward.exponential_integral (div_pos box.decay_pos pos) 0 length
  simp only [sub_zero, inv_div] at bound
  have integrable : IntervalIntegrable (fun clock => |gap curve entry path 0| * Real.exp (-(decay small large / eps * clock)))
      volume 0 length := (continuous_const.mul exponential).intervalIntegrable _ _
  apply (intervalIntegral.integral_mono_on track.length_nonneg
    (regular.abs.intervalIntegrable_of_Icc track.length_nonneg) (integrable.add intervalIntegrable_const)
    (fun _ mem => track.decays box pos tiny mem)).trans
  rw [intervalIntegral.integral_add integrable intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, add_mul]
  exact add_le_add (le_trans (mul_le_mul_of_nonneg_left bound (abs_nonneg _))
    (mul_le_mul_of_nonneg_right size (div_pos pos box.decay_pos).le)) le_rfl

end LongestPeriod.Branch
