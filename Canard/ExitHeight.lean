module

public import Canard.AttractingBranch

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Airy

theorem Equation.smooth {value rate : ℝ → ℝ} (eq : Equation value rate) :
    ContDiff ℝ ∞ value ∧ ContDiff ℝ ∞ rate := by
  have both (order : ℕ) : ContDiff ℝ order value ∧ ContDiff ℝ order rate := by
    induction order with
    | zero => simpa using And.intro eq.continuous eq.slope_continuous
    | succ order previous =>
      have first : deriv value = rate := funext fun arg => (eq.first arg).deriv
      have second : deriv rate = fun arg => arg * value arg := funext fun arg => (eq.second arg).deriv
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, contDiff_succ_iff_deriv, first, second]
      exact ⟨⟨fun arg => (eq.first arg).differentiableAt, by simp, previous.2⟩,
        fun arg => (eq.second arg).differentiableAt, by simp, contDiff_id.mul previous.1⟩
  exact ⟨contDiff_infty.mpr (fun order => (both order).1), contDiff_infty.mpr (fun order => (both order).2)⟩

namespace Basis
variable (basis : Basis)

def start (initial point : ℝ) := basis.first point - (-initial / scale ^ 2) * basis.second point

def startRate (initial point : ℝ) := basis.firstRate point - (-initial / scale ^ 2) * basis.secondRate point

def firstRoot (initial : ℝ) := root (basis.start initial)

def exitMap (initial : ℝ) := -scale * basis.firstRoot initial

def trajectory (initial : ℝ) := profile (basis.start initial) (basis.startRate initial)

theorem start_eq (initial : ℝ) : Equation (basis.start initial) (basis.startRate initial) :=
  basis.eqFirst.subtract basis.eqSecond _

theorem start_unit (initial : ℝ) : basis.start initial 0 = 1 := by
  simp [start, basis.firstAt, basis.secondAt]

theorem trajectory_initial (initial : ℝ) : basis.trajectory initial 0 = initial := by
  have positive := scale_pos
  simp [trajectory, profile, argument, startRate, basis.start_unit, basis.firstRateAt, basis.secondRateAt]
  field_simp

theorem exit_positive (initial : ℝ) : 0 < basis.exitMap initial :=
  (basis.start_eq initial).exit_pos (basis.start_unit initial)

theorem trajectory_diff (initial : ℝ) {height : ℝ} (member : height ∈ Ico 0 (basis.exitMap initial)) :
    HasDerivAt (basis.trajectory initial) (height + basis.trajectory initial height ^ 2 / 2) height :=
  (basis.start_eq initial).regular_segment (basis.start_unit initial) member

theorem trajectory_pole (initial : ℝ) : Tendsto (basis.trajectory initial) (𝓝[<] (basis.exitMap initial)) atTop :=
  (basis.start_eq initial).pole (basis.start_unit initial)

theorem firstRoot_spec (initial : ℝ) : IsGreatest {point | point ≤ 0 ∧ basis.start initial point = 0}
    (basis.firstRoot initial) := (basis.start_eq initial).root_spec (basis.start_unit initial)

theorem firstRoot_negative (initial : ℝ) : basis.firstRoot initial < 0 :=
  (basis.start_eq initial).root_neg (basis.start_unit initial)

theorem below_root {initial lower : ℝ} (below : lower < basis.firstRoot initial) :
    ∃ point ∈ Ioo lower (basis.firstRoot initial), basis.start initial point < 0 := by
  have diff := (basis.start_eq initial).first (basis.firstRoot initial)
  have tends := (hasDerivAt_iff_tendsto_slope_left_right.mp diff).1
  have pos := (basis.start_eq initial).root_simple (basis.start_unit initial)
  obtain ⟨point, gt, before, after⟩ := ((tends.eventually_const_lt pos).and
    ((show ∀ᶠ arg in 𝓝[<] (basis.firstRoot initial), arg ∈ Iio (basis.firstRoot initial) from
      self_mem_nhdsWithin).and ((eventually_gt_nhds below).filter_mono nhdsWithin_le_nhds))).exists
  rw [slope_def_field, (basis.firstRoot_spec initial).1.2, sub_zero,
    lt_div_iff_of_neg (sub_neg.mpr before), zero_mul] at gt
  exact ⟨point, ⟨after, before⟩, gt⟩

theorem firstRoot_continuous : Continuous basis.firstRoot := by
  have continuous : Continuous (fun pair : ℝ × ℝ => basis.start pair.1 pair.2) := by
    have first := basis.eqFirst.continuous
    have second := basis.eqSecond.continuous
    unfold start
    fun_prop
  refine continuous_iff_continuousAt.mpr fun initial => tendsto_order.mpr ⟨?_, ?_⟩
  · intro lower below
    obtain ⟨point, inside, negative⟩ := basis.below_root below
    have nonpos := (inside.2.trans (basis.firstRoot_negative initial)).le
    have limit := (continuous.comp (continuous_id'.prodMk (continuous_const (y := point)))).tendsto initial
    filter_upwards [limit.eventually_lt_const negative] with nearby neg
    obtain ⟨arg, bounds, zero⟩ := intermediate_value_Icc nonpos
      (basis.start_eq nearby).continuous.continuousOn (show (0 : ℝ) ∈ Icc (basis.start nearby point)
        (basis.start nearby 0) from ⟨neg.le, by simp [basis.start_unit]⟩)
    exact inside.1.trans_le (bounds.1.trans ((basis.firstRoot_spec nearby).2 ⟨bounds.2, zero⟩))
  · intro upper above
    have contained : {initial} ×ˢ Icc upper 0 ⊆ (fun pair : ℝ × ℝ => basis.start pair.1 pair.2) ⁻¹' Ioi 0 := by
      rintro ⟨arg, point⟩ ⟨same, inside⟩
      change arg = initial at same
      subst arg
      exact (basis.start_eq initial).after_root (basis.start_unit initial) ⟨above.trans_le inside.1, inside.2⟩
    obtain ⟨horizontal, _, opened, _, member, covered, positive⟩ := generalized_tube_lemma
      isCompact_singleton isCompact_Icc (isOpen_Ioi.preimage continuous) contained
    filter_upwards [opened.mem_nhds (member (mem_singleton initial))] with nearby inside
    by_contra! contrary
    obtain ⟨left, zero⟩ := (basis.firstRoot_spec nearby).1
    have gt : 0 < basis.start nearby (basis.firstRoot nearby) :=
      positive (a := (nearby, basis.firstRoot nearby)) ⟨inside, covered ⟨contrary, left⟩⟩
    exact gt.ne' zero

theorem second_nonzero (initial : ℝ) : basis.second (basis.firstRoot initial) ≠ 0 := by
  intro zero
  have first := (basis.firstRoot_spec initial).1.2
  rw [start, zero, mul_zero, sub_zero] at first
  have det := basis.det (basis.firstRoot initial)
  norm_num [first, zero] at det

def inverseLabel (point : ℝ) := -(scale ^ 2) * (basis.first point / basis.second point)

theorem label_at_root (initial : ℝ) : basis.inverseLabel (basis.firstRoot initial) = initial := by
  have first := (basis.firstRoot_spec initial).1.2
  rw [start, sub_eq_zero] at first
  have positive := scale_pos
  rw [inverseLabel, first, mul_div_cancel_right₀ _ (basis.second_nonzero initial)]
  field_simp

theorem label_diff {point : ℝ} (regular : basis.second point ≠ 0) :
    HasDerivAt basis.inverseLabel (scale ^ 2 / basis.second point ^ 2) point := by
  apply (((basis.eqFirst.first point).div (basis.eqSecond.first point) regular).const_mul
    (-(scale ^ 2))).congr_deriv
  have det := basis.det point
  rw [show basis.firstRate point * basis.second point - basis.first point * basis.secondRate point = -1
    by linarith]
  ring

theorem firstRoot_diff (initial : ℝ) : HasDerivAt basis.firstRoot
    (basis.second (basis.firstRoot initial) ^ 2 / scale ^ 2) initial := by
  have positive := scale_pos
  have regular := basis.second_nonzero initial
  simpa only [inv_div] using HasDerivAt.of_local_left_inverse
    (basis.firstRoot_continuous.continuousAt (x := initial)) (basis.label_diff regular)
    (by positivity) (Eventually.of_forall basis.label_at_root)

theorem firstRoot_smooth : ContDiff ℝ ∞ basis.firstRoot := by
  rw [contDiff_infty]
  intro order
  induction order with
  | zero => simpa using basis.firstRoot_continuous
  | succ order previous =>
    have diff : deriv basis.firstRoot = fun initial => basis.second (basis.firstRoot initial) ^ 2 / scale ^ 2 :=
      funext fun initial => (basis.firstRoot_diff initial).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, diff]
    refine ⟨fun initial => (basis.firstRoot_diff initial).differentiableAt, by simp, ?_⟩
    exact ((((basis.eqSecond.smooth.1.of_le (by simp)).comp previous).pow 2).div_const _)

theorem exit_smooth : ContDiff ℝ ∞ basis.exitMap := contDiff_const.mul basis.firstRoot_smooth

theorem exit_deriv_neg (initial : ℝ) : deriv basis.exitMap initial < 0 := by
  have regular := basis.second_nonzero initial
  have positive := scale_pos
  have diff : deriv basis.exitMap initial = _ := ((basis.firstRoot_diff initial).const_mul (-scale)).deriv
  rw [diff]
  exact mul_neg_of_neg_of_pos (by linarith) (by positivity)

end Basis
end LongestPeriod.Airy
