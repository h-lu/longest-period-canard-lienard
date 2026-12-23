module

public import Canard.CenterRange

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Competitor

def primitive (func : ℝ → ℝ) (base pos : ℝ) := ∫ point in base..pos, func point

def potential (slow : ℝ → ℝ) (bias center : ℝ) := primitive (fun point => slow point - bias) center

def energy (slow : ℝ → ℝ) (eps bias center shift : ℝ) (state : Plane) :=
  eps * potential slow bias center state.1 + (state.2 - shift) ^ 2 / 2

def taper (radius pos : ℝ) := max 0 (radius + 1 - |pos|)

def modifier (radius : ℝ) := primitive (taper radius) 0

def guarded (slow : ℝ → ℝ) (eps bias center radius : ℝ) (state : Plane) :=
  energy slow eps bias center 0 state - eps * modifier radius state.1 * state.2

def drift (fast slow : ℝ → ℝ) (eps bias radius : ℝ) (state : Plane) :=
  (bias - slow state.1) * (fast state.1 - eps * modifier radius state.1) +
    taper radius state.1 * (state.2 * (fast state.1 - state.2))

variable {fast slow func : ℝ → ℝ} {eps bias center radius fold lower upper base pos : ℝ} {path : ℝ → Plane}

theorem primitive_diff (cont : Continuous func) (base pos : ℝ) : HasDerivAt (primitive func base) (func pos) pos :=
  intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _) (cont.stronglyMeasurableAtFilter _ _)
    cont.continuousAt

theorem primitive_continuous (cont : Continuous func) (base : ℝ) : Continuous (primitive func base) :=
  continuous_iff_continuousAt.mpr fun _ => (primitive_diff cont base _).continuousAt

theorem potential_nonneg (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper)
    (root : slow center = bias) (pos : ℝ) : 0 ≤ potential slow bias center pos := by
  unfold potential primitive
  rcases le_total center pos with right | left
  · refine intervalIntegral.integral_nonneg right fun point here => sub_nonneg.mpr ?_
    rcases here.1.eq_or_lt with same | after
    · exact (same ▸ root : slow point = bias).ge
    exact ((control.sign member root _).2 after).le
  rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg left fun point here => neg_nonneg.mpr (sub_nonpos.mpr ?_)
  rcases here.2.eq_or_lt with same | before
  · exact (same.symm ▸ root : slow point = bias).le
  exact ((control.sign member root _).1 before).le

theorem energy_diff (cont : Continuous slow) (sol : Solves (field fast slow eps bias) path)
    (center shift time : ℝ) : HasDerivAt (energy slow eps bias center shift ∘ path)
      (eps * (bias - slow (abscissa path time)) * (fast (abscissa path time) - shift)) time := by
  have first := primitive_diff (cont.sub (continuous_const (y := bias))) center (abscissa path time)
  have second := (sol.vertical time).sub_const shift
  apply (((first.comp time (sol.horizontal time)).const_mul eps).add ((second.fun_pow 2).div_const 2)).congr_deriv
  simp only [abscissa, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem taper_continuous (radius : ℝ) : Continuous (taper radius) := by unfold taper; fun_prop

theorem taper_zero (far : radius + 1 ≤ |pos|) : taper radius pos = 0 :=
  max_eq_left (sub_nonpos.mpr far)

theorem modifier_constant (far : ∀ point ∈ uIcc base pos, radius + 1 ≤ |point|) :
    modifier radius pos = modifier radius base := by
  have regular := taper_continuous radius
  have zero : ∫ point in base..pos, taper radius point = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => 0) (fun _ mem => taper_zero (far _ mem))).trans
      intervalIntegral.integral_zero
  unfold modifier primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (regular.intervalIntegrable 0 base)
    (regular.intervalIntegrable base pos), zero, add_zero]

theorem modifier_bounded (positive : 0 < radius) : ∃ size > 0, ∀ pos, |modifier radius pos| ≤ size := by
  let edge := radius + 1
  have high : 0 < edge := by unfold edge; positivity
  have cont := primitive_continuous (taper_continuous radius) 0
  obtain ⟨bound, all⟩ := (isCompact_Icc (a := -edge) (b := edge)).exists_bound_of_continuousOn cont.continuousOn
  have within (point : ℝ) (mem : point ∈ Icc (-edge) edge) : |modifier radius point| ≤ max 1 bound := by
    rw [← Real.norm_eq_abs]
    exact (all point mem).trans (le_max_right _ _)
  refine ⟨max 1 bound, zero_lt_one.trans_le (le_max_left _ _), fun point => ?_⟩
  rcases lt_or_ge point (-edge) with west | right
  · rw [modifier_constant (base := -edge) (by
      rw [uIcc_of_ge west.le]
      exact fun value mem => le_abs.mpr (Or.inr (le_neg.mp mem.2)))]
    exact within _ (left_mem_Icc.mpr (neg_le_self high.le))
  rcases le_or_gt point edge with middle | east
  · exact within point ⟨right, middle⟩
  rw [modifier_constant (base := edge) (by
    rw [uIcc_of_le east.le]
    exact fun value mem => le_abs.mpr (Or.inl mem.1))]
  exact within _ (right_mem_Icc.mpr (neg_le_self high.le))

theorem guarded_diff (cont : Continuous slow) (sol : Solves (field fast slow eps bias) path)
    (center radius time : ℝ) : HasDerivAt (guarded slow eps bias center radius ∘ path)
      (eps * drift fast slow eps bias radius (path time)) time := by
  have diff := primitive_diff (taper_continuous radius) 0 (abscissa path time)
  apply ((energy_diff cont sol center 0 time).sub
    (((diff.comp time (sol.horizontal time)).const_mul eps).mul (sol.vertical time))).congr_deriv
  simp only [drift, abscissa, modifier, Function.comp_apply]
  ring

theorem guarded_continuous (cont : Continuous slow) (eps bias center radius : ℝ) :
    Continuous (guarded slow eps bias center radius) := by
  have first : Continuous (potential slow bias center) := primitive_continuous (cont.sub continuous_const) center
  have second : Continuous (modifier radius) := primitive_continuous (taper_continuous radius) 0
  unfold guarded energy
  fun_prop

end LongestPeriod.Competitor
