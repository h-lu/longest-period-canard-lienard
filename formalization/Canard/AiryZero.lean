module

public import Canard.AiryDecay

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Airy

variable {value rate : ℝ → ℝ}

theorem Equation.negative_zero (eq : Equation value rate) (unit : value 0 = 1) :
    ∃ point ≤ 0, value point = 0 := by
  by_contra! none
  have positive (point : ℝ) (nonpos : point ≤ 0) : 0 < value point := by
    by_contra! contrary
    obtain ⟨root, inside, zero⟩ := intermediate_value_Icc nonpos eq.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (value point) (value 0) from ⟨contrary, by simp [unit]⟩)
    exact none root inside.2 zero
  have concave : AntitoneOn rate (Iic 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic ..) eq.slope_continuous.continuousOn
      (fun arg _ => (eq.second arg).hasDerivWithinAt) ?_
    exact fun arg inside => mul_nonpos_of_nonpos_of_nonneg (interior_subset inside)
      (positive arg (interior_subset inside)).le
  have nonpos (point : ℝ) (left : point ≤ 0) : rate point ≤ 0 := by
    by_contra! gt
    let far := point - value point / rate point
    have before : far < point := sub_lt_self _ (div_pos (positive point left) gt)
    obtain ⟨arg, inside, slopeEq⟩ := exists_hasDerivAt_eq_slope value rate before
      eq.continuous.continuousOn (fun arg _ => eq.first arg)
    have lower := concave (mem_Iic.mpr (inside.2.le.trans left)) (mem_Iic.mpr left) inside.2.le
    rw [slopeEq, le_div_iff₀ (sub_pos.mpr before), show point - far = value point / rate point by
      unfold far; ring, mul_div_cancel₀ _ gt.ne'] at lower
    exact (positive far (before.le.trans left)).not_ge (by linarith)
  have anti : AntitoneOn value (Iic 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic ..)
    eq.continuous.continuousOn (fun arg _ => (eq.first arg).hasDerivWithinAt)
    (fun arg member => nonpos arg (interior_subset member))
  let far := rate (-1) - 2
  have before : far < -1 := by unfold far; linarith [nonpos (-1) (by norm_num)]
  obtain ⟨arg, inside, slopeEq⟩ := exists_hasDerivAt_eq_slope rate (fun arg => arg * value arg)
    before eq.slope_continuous.continuousOn (fun arg _ => eq.second arg)
  have negative : arg ≤ 0 := by linarith [inside.2]
  have lower := anti (mem_Iic.mpr negative) (mem_Iic.mpr le_rfl) negative
  rw [unit] at lower
  have upper : arg * value arg ≤ -1 := by
    nlinarith only [inside.2, mul_le_mul_of_nonpos_left lower negative]
  rw [slopeEq, div_le_iff₀ (sub_pos.mpr before)] at upper
  have bound := nonpos far (by linarith)
  unfold far at upper bound
  linarith

def root (value : ℝ → ℝ) := sSup {point : ℝ | point ≤ 0 ∧ value point = 0}

theorem Equation.root_spec (eq : Equation value rate) (unit : value 0 = 1) :
    IsGreatest {point : ℝ | point ≤ 0 ∧ value point = 0} (root value) := by
  have closed : IsClosed {point : ℝ | point ≤ 0 ∧ value point = 0} :=
    isClosed_Iic.inter (isClosed_eq eq.continuous continuous_const)
  have bounded : BddAbove {point : ℝ | point ≤ 0 ∧ value point = 0} := ⟨0, fun _ member => member.1⟩
  obtain ⟨point, nonpos, zero⟩ := eq.negative_zero unit
  exact ⟨closed.csSup_mem ⟨point, nonpos, zero⟩ bounded, fun _ member => le_csSup bounded member⟩

theorem Equation.root_neg (eq : Equation value rate) (unit : value 0 = 1) : root value < 0 := by
  obtain ⟨nonpos, zero⟩ := (eq.root_spec unit).1
  exact lt_of_le_of_ne nonpos (fun same => by rw [same, unit] at zero; norm_num at zero)

theorem Equation.after_root (eq : Equation value rate) (unit : value 0 = 1)
    {point : ℝ} (inside : point ∈ Ioc (root value) 0) : 0 < value point := by
  by_contra! contrary
  obtain ⟨arg, bounds, zero⟩ := intermediate_value_Icc inside.2 eq.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (value point) (value 0) from ⟨contrary, by simp [unit]⟩)
  exact (inside.1.trans_le bounds.1).not_ge ((eq.root_spec unit).2 ⟨bounds.2, zero⟩)

theorem Equation.root_simple (eq : Equation value rate) (unit : value 0 = 1) : 0 < rate (root value) := by
  have neg := eq.root_neg unit
  obtain ⟨point, inside, slopeEq⟩ := exists_hasDerivAt_eq_slope value rate neg
    eq.continuous.continuousOn (fun arg _ => eq.first arg)
  have positive : 0 < rate point := by
    rw [slopeEq, unit, (eq.root_spec unit).1.2, sub_zero]
    exact div_pos one_pos (sub_pos.mpr neg)
  have anti : AntitoneOn rate (Icc (root value) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) eq.slope_continuous.continuousOn
      (fun arg _ => (eq.second arg).hasDerivWithinAt) ?_
    intro arg member
    rw [interior_Icc] at member
    exact mul_nonpos_of_nonpos_of_nonneg member.2.le (eq.after_root unit (Ioo_subset_Ioc_self member)).le
  exact positive.trans_le (anti (left_mem_Icc.mpr neg.le) (Ioo_subset_Icc_self inside) inside.1.le)

theorem Equation.log_slope_pole (eq : Equation value rate) (unit : value 0 = 1) :
    Tendsto (fun point => rate point / value point) (𝓝[>] (root value)) atTop := by
  refine tendsto_atTop.mpr fun bound => ?_
  have positive : 0 < rate (root value) - bound * value (root value) := by
    rw [(eq.root_spec unit).1.2, mul_zero, sub_zero]; exact eq.root_simple unit
  have limit := (eq.slope_continuous.sub ((continuous_const (y := bound)).mul eq.continuous)).tendsto
    (root value)
  filter_upwards [(limit.eventually_const_lt positive).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin, (eventually_lt_nhds (eq.root_neg unit)).filter_mono nhdsWithin_le_nhds]
    with arg gt after before
  exact (le_div_iff₀ (eq.after_root unit ⟨after, before.le⟩)).mpr (sub_pos.mp gt).le

theorem Principal.largest (sol : Principal) : IsGreatest {point | sol.value point = 0} (root sol.value) := by
  refine ⟨(sol.equation.root_spec sol.unit).1.2, ?_⟩
  intro arg zero
  apply (sol.equation.root_spec sol.unit).2
  exact ⟨le_of_not_gt fun gt => (sol.positive arg gt.le).ne' zero, zero⟩

theorem Principal.positive_above (sol : Principal) {point : ℝ} (after : root sol.value < point) :
    0 < sol.value point := by
  rcases le_total point 0 with before | nonneg
  · exact sol.equation.after_root sol.unit ⟨after, before⟩
  · exact sol.positive point nonneg

end LongestPeriod.Airy
