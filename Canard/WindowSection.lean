module

public import Canard.FlowWindow
public import Canard.ImplicitSection

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod

variable {State Param : Type}
  [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param] [CompleteSpace Param]

structure Hit (rhs : Param × State → State) (tube : Set (Param × State))
    (sectionMap : State →L[ℝ] ℝ) (target bound : ℝ) (data : Param × State) (result : ℝ × State) : Prop where
  positive : 0 < result.1
  position : sectionMap result.2 = target
  follows : ∃ path, path 0 = data.2 ∧ path result.1 = result.2 ∧
    Follows (fun state => rhs (data.1, state)) path (Icc 0 result.1) ∧
    ∀ time ∈ Icc 0 result.1, (data.1, path time) ∈ tube ∧ ‖path time‖ ≤ bound

omit [CompleteSpace State] in
theorem smooth_root {equation : Param × ℝ → ℝ} {base : Param} {time rate : ℝ}
    (smooth : ContDiffAt ℝ ∞ equation (base, time))
    (derivation : HasDerivAt (fun arg => equation (base, arg)) rate time) (crosses : rate ≠ 0) :
    ∃ solve : Param → ℝ, solve base = time ∧ ContDiffAt ℝ ∞ solve base ∧
      ∀ᶠ data in 𝓝 base, equation (data, solve data) = equation (base, time) := by
  have order : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have safe : fderiv ℝ equation (base, time) (0, 1) ≠ 0 :=
    (vertical_derivative smooth).unique derivation ▸ crosses
  have invertible := I41.isInvertible_of_apply_one_ne_zero
    (linear := (fderiv ℝ equation (base, time)).comp (ContinuousLinearMap.inr ℝ Param ℝ)) safe
  exact ⟨smooth.implicitFunction order invertible, smooth.implicitFunction_apply_self order invertible,
    smooth.contDiffAt_implicitFunction order invertible, smooth.eventually_apply_implicitFunction order invertible⟩

theorem window_section {rhs : Param × State → State} {tube : Set (Param × State)}
    {param : Param} {reference : ℝ → State} {start stop time : ℝ} {sectionMap : State →L[ℝ] ℝ}
    (before : start < 0) (interior : time ∈ Ioo 0 stop) (opened : IsOpen tube)
    (smooth : ContDiffOn ℝ ∞ rhs tube) (inside : ∀ clock ∈ Icc start stop, (param, reference clock) ∈ tube)
    (equation : Follows (fun state => rhs (param, state)) reference (Icc start stop))
    (crosses : sectionMap (rhs (param, reference time)) ≠ 0) :
    ∃ (bound : ℝ) (solve : Param × State → ℝ × State),
      solve (param, reference 0) = (time, reference time) ∧ ContDiffAt ℝ ∞ solve (param, reference 0) ∧
      ∀ᶠ data in 𝓝 (param, reference 0), Hit rhs tube sectionMap (sectionMap (reference time)) bound data (solve data) := by
  have after := interior.1.trans interior.2
  have mem : time ∈ Ioo start stop := ⟨before.trans interior.1, interior.2⟩
  obtain ⟨flow, nearby, uniform, regular⟩ := window_solution before after opened smooth inside equation
  let base := (param, reference 0)
  let eval := fun pair : (Param × State) × ℝ => flow pair.1 pair.2
  have full : ContDiffAt ℝ ∞ eval (base, time) :=
    (regular time mem).comp (f := fun pair : (Param × State) × ℝ => (pair.2, pair.1)) (base, time) (by fun_prop)
  have same : flow base time = reference time :=
    tendsto_nhds_unique (show ContinuousAt (fun input => flow input time) base from
      ((regular time mem).comp (f := fun input => (time, input)) base (by fun_prop)).continuousAt)
      (uniform.tendsto_at (Ioo_subset_Icc_self mem))
  let condition := fun pair => sectionMap (eval pair)
  have diff : HasDerivAt (fun clock => condition (base, clock)) (sectionMap (rhs (param, reference time))) time := by
    have derivation := nearby.self_of_nhds.2.1 time mem
    rw [same] at derivation
    exact sectionMap.hasFDerivAt.comp_hasDerivAt time derivation
  obtain ⟨clock, center, depends, matched⟩ := smooth_root (equation := condition)
    (sectionMap.contDiff.contDiffAt.comp (base, time) full) diff crosses
  obtain ⟨size, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn (HasDerivAt.continuousOn equation)
  let solve := fun data => (clock data, flow data (clock data))
  have readout : ContDiffAt ℝ ∞ (fun data => flow data (clock data)) base := by
    rw [← center] at full
    exact full.comp (f := fun data => (data, clock data)) base (contDiffAt_id.prodMk depends)
  refine ⟨size + 1, solve, ?_, depends.prodMk readout, ?_⟩
  · change (clock base, flow base (clock base)) = _
    rw [center, same]
  have times : Tendsto clock (𝓝 base) (𝓝 time) := center ▸ depends.continuousAt.tendsto
  filter_upwards [nearby, matched, times.eventually (Ioo_mem_nhds interior.1 interior.2),
    tendstoUniformlyOn_iff.mp uniform 1 zero_lt_one] with data solution hit range close
  have sub : Icc 0 (clock data) ⊆ Ioo start stop := Icc_subset_Ioo before range.2
  refine ⟨range.1, hit.trans (congrArg sectionMap same), flow data,
    solution.1, rfl, fun _ member => solution.2.1 _ (sub member), ?_⟩
  intro arg member
  have valid := Ioo_subset_Icc_self (sub member)
  refine ⟨solution.2.2 _ valid, ?_⟩
  have triangle := dist_triangle (flow data arg) (reference arg) 0
  rw [dist_zero_right, dist_zero_right, dist_comm] at triangle
  linarith [bounded arg valid, close arg valid]

end LongestPeriod
