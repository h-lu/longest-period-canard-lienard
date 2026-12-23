module

public import Canard.DrivenFlow

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Driven

variable {Param Input State : Type}
  [NormedAddCommGroup Param] [NormedSpace ℝ Param] [CompleteSpace Param]
  [NormedAddCommGroup Input] [NormedSpace ℝ Input] [CompleteSpace Input]
  [NormedAddCommGroup State] [NormedSpace ℝ State] [CompleteSpace State]

structure Curve (field : Param × Input × State → State) (tube : Set (Param × Input × State))
    (data : Data Param Input State) (path : ℝ → State) : Prop where
  start : path 0 = data.2.2
  inside : ∀ time ∈ Window, (data.1, data.2.1 (clamp time), path time) ∈ tube
  diff : ∀ time ∈ Window, HasDerivAt path (field (data.1, data.2.1 (clamp time), path time)) time

variable {field : Param × Input × State → State} {tube : Set (Param × Input × State)}
  {data : Data Param Input State} {path : ℝ → State} {signal : Signal State}

omit [CompleteSpace Param] [CompleteSpace Input] in
theorem Curve.integrates (curve : Curve field tube data path) (smooth : ContDiffOn ℝ ∞ field tube) :
    ∃ signal : Signal State, IntegralCurve field tube data signal ∧ ∀ time : Window, signal time = path time := by
  let signal : Signal State := ⟨fun time => path time,
    continuousOn_iff_continuous_domRestrict.mp (HasDerivAt.continuousOn curve.diff)⟩
  have safe (time : Window) : (data.1, data.2.1 time, signal time) ∈ tube := by
    have valid := curve.inside time time.2
    rw [clamp_coe] at valid
    exact valid
  refine ⟨signal, ⟨safe, ?_⟩, fun _ => rfl⟩
  intro time
  let rate := fun clock => field (data.1, data.2.1 (clamp clock), signal (clamp clock))
  have cont : Continuous rate := smooth.continuousOn.comp_continuous
    (continuous_const.prodMk ((data.2.1.continuous.comp clamp_cont).prodMk (signal.continuous.comp clamp_cont)))
    (fun _ => safe _)
  have deriv (clock : ℝ) (mem : clock ∈ uIcc 0 (time : ℝ)) : HasDerivAt path (rate clock) clock := by
    have inside := uIcc_subset_Icc (show (0 : ℝ) ∈ Window from ⟨le_rfl, zero_le_one⟩) time.2 mem
    change HasDerivAt path (field (data.1, data.2.1 (clamp clock), path (clamp clock))) clock
    rw [clamp_mem inside]; exact curve.diff _ inside
  change path time = data.2.2 + ∫ clock in (0 : ℝ)..(time : ℝ), rate clock
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (cont.intervalIntegrable _ _), curve.start]
  abel

omit [CompleteSpace Param] [CompleteSpace Input] in
theorem IntegralCurve.differentiates (curve : IntegralCurve field tube data signal)
    (smooth : ContDiffOn ℝ ∞ field tube) :
    ∃ path, Curve field tube data path ∧ ∀ time : Window, signal time = path time := by
  let rate := fun clock => field (data.1, data.2.1 (clamp clock), signal (clamp clock))
  have cont : Continuous rate := smooth.continuousOn.comp_continuous
    (continuous_const.prodMk ((data.2.1.continuous.comp clamp_cont).prodMk (signal.continuous.comp clamp_cont)))
    (fun _ => curve.1 _)
  let path := fun time => data.2.2 + ∫ clock in (0 : ℝ)..time, rate clock
  have value (time : ℝ) (mem : time ∈ Window) : signal (clamp time) = path time := by
    change signal (clamp time) = data.2.2 + ∫ clock in (0 : ℝ)..time, rate clock
    rw [curve.2 (clamp time), clamp_mem mem]
  refine ⟨path, ⟨by simp [path], ?_, ?_⟩, curve.2⟩
  · intro time mem
    rw [← value time mem]
    exact curve.1 _
  · intro time mem
    rw [← value time mem]
    exact (intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 time)
      (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt).const_add _

theorem endpoint (opened : IsOpen tube) (smooth : ContDiffOn ℝ ∞ field tube)
    (curve : Curve field tube data path) :
    ∃ terminal : Data Param Input State → State,
      terminal data = path 1 ∧ ContDiffAt ℝ ∞ terminal data ∧
      ∀ᶠ other in 𝓝 data, ∃ candidate, Curve field tube other candidate ∧ terminal other = candidate 1 := by
  obtain ⟨reference, solves, agrees⟩ := curve.integrates smooth
  obtain ⟨solution, exactAt, depends, nearby⟩ := solve opened smooth solves
  let last : Window := ⟨1, zero_le_one, le_rfl⟩
  refine ⟨fun other => solution other last, ?_,
    (I41.evalCLM (E := State) last).contDiff.contDiffAt.comp data depends, ?_⟩
  · change solution data last = path 1
    rw [exactAt]; exact agrees last
  filter_upwards [nearby] with other integral
  obtain ⟨candidate, differential, same⟩ := integral.differentiates smooth
  exact ⟨candidate, differential, same last⟩

end LongestPeriod.Driven
