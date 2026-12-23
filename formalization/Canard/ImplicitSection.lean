module

public import Canard.I41Flow
public import Canard.Model

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace I41

theorem det2_map_eq_det2_mul (linear : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (first last : ℝ × ℝ) :
    det2 (linear first) (linear last) = det2 (linear (1, 0)) (linear (0, 1)) * det2 first last := by
  have left : first = first.1 • (1, 0) + first.2 • (0, 1) := by ext <;> simp
  have right : last = last.1 • (1, 0) + last.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [left, right]
  simp only [map_add, map_smul, det2_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem isInvertible_of_apply_one_ne_zero {linear : ℝ →L[ℝ] ℝ} (nonzero : linear 1 ≠ 0) :
    linear.IsInvertible := by
  let inverse : ℝ →L[ℝ] ℝ := (linear 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have first : inverse.comp linear = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro value
    calc inverse (linear value) = (linear 1)⁻¹ * linear (value • (1 : ℝ)) := by simp [inverse]
      _ = (linear 1)⁻¹ * (value * linear 1) := by rw [linear.map_smul, smul_eq_mul]
      _ = value := by field_simp
  have last : linear.comp inverse = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro value
    calc linear (inverse value) = linear (((linear 1)⁻¹ * value) • (1 : ℝ)) := by simp [inverse, smul_eq_mul]
      _ = ((linear 1)⁻¹ * value) * linear 1 := by rw [linear.map_smul, smul_eq_mul]
      _ = value := by field_simp
  exact ContinuousLinearMap.IsInvertible.of_inverse last first

end I41

namespace LongestPeriod

variable {Param : Type*} [NormedAddCommGroup Param] [NormedSpace ℝ Param] [CompleteSpace Param]
  {equation : Param × ℝ → ℝ} {base : Param} {root slope : ℝ}

structure ImplicitSection (equation : Param × ℝ → ℝ) (base : Param) (root : ℝ) (solve : Param → ℝ) : Prop where
  center : solve base = root
  smooth : ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ solve data
  satisfies : ∀ᶠ data in 𝓝 base, equation (data, solve data) = equation (base, root)
  unique : ∀ᶠ pair in 𝓝 (base, root), equation pair = equation (base, root) ↔ solve pair.1 = pair.2

omit [CompleteSpace Param] in
theorem vertical_derivative (smooth : ContDiffAt ℝ ∞ equation (base, root)) :
    HasDerivAt (fun level => equation (base, level)) (fderiv ℝ equation (base, root) (0, 1)) root := by
  have diff := (smooth.differentiableAt (by simp)).hasFDerivAt
  exact diff.comp_hasDerivAt root ((hasDerivAt_const root base).prodMk (hasDerivAt_id' root))

theorem implicit_section (smooth : ∀ᶠ pair in 𝓝 (base, root), ContDiffAt ℝ ∞ equation pair)
    (diff : HasDerivAt (fun level => equation (base, level)) slope root) (nonzero : slope ≠ 0) :
    ∃ solve, ImplicitSection equation base root solve := by
  have central := smooth.self_of_nhds
  have order : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have safe : fderiv ℝ equation (base, root) (0, 1) ≠ 0 :=
    (vertical_derivative central).unique diff ▸ nonzero
  have invertible := I41.isInvertible_of_apply_one_ne_zero
    (linear := (fderiv ℝ equation (base, root)).comp (ContinuousLinearMap.inr ℝ Param ℝ)) safe
  let solve := central.implicitFunction order invertible
  have center : solve base = root := central.implicitFunction_apply_self order invertible
  have near : ContDiffAt ℝ ∞ solve base := central.contDiffAt_implicitFunction order invertible
  have satisfies := central.eventually_apply_implicitFunction order invertible
  have unique := central.eventually_apply_eq_iff_implicitFunction order invertible
  refine ⟨solve, center, ?_, satisfies, unique⟩
  have tends : Tendsto (fun data => (data, solve data)) (𝓝 base) (𝓝 (base, root)) := by
    rw [← center]
    exact tendsto_id.prodMk_nhds near.continuousAt
  have good := ((central.continuousAt_fderiv order).clm_apply continuousAt_const).eventually_ne safe
  filter_upwards [tends.eventually smooth, tends.eventually good, tends.eventually unique.eventually_nhds,
    satisfies] with data regular trans localUnique value
  have actual : (fderiv ℝ equation (data, solve data) ∘L ContinuousLinearMap.inr ℝ Param ℝ).IsInvertible :=
    I41.isInvertible_of_apply_one_ne_zero trans
  let localSolve := regular.implicitFunction order actual
  have atCenter : localSolve data = solve data := regular.implicitFunction_apply_self order actual
  have localSmooth : ContDiffAt ℝ ∞ localSolve data := regular.contDiffAt_implicitFunction order actual
  have close : Tendsto (fun point => (point, localSolve point)) (𝓝 data) (𝓝 (data, solve data)) := by
    rw [← atCenter]
    exact tendsto_id.prodMk_nhds localSmooth.continuousAt
  apply localSmooth.congr_of_eventuallyEq
  filter_upwards [close.eventually localUnique, regular.eventually_apply_implicitFunction order actual]
    with point same eq
  exact same.mp (eq.trans value)

end LongestPeriod
