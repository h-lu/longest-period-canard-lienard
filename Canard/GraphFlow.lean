module

public import Canard.LogDrift

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

abbrev GraphEvolution := Parameters × Plane → ℝ → Plane

structure ClockPath (fast slow : ℝ → ℝ) (fold start stop : ℝ) (data : Parameters × Plane) (path : ℝ → Plane) : Prop where
  initial : path 0 = data.2
  regular : ContinuousOn path (Icc start stop)
  equation : Follows (fun point => rhs fast slow fold (data.1, point)) path (Ioo start stop)
  safe : ∀ time ∈ Icc start stop, (data.1, path time) ∈ domain slow fold

def clockVolume (fast slow : ℝ → ℝ) (fold : ℝ) (param : Parameters) (path : ℝ → Plane) (time : ℝ) :=
  Real.exp (∫ clock in (0 : ℝ)..time, I41.trace2 (fderiv ℝ
    (fun point => rhs fast slow fold (param, point)) (path clock)))

structure GraphFlow (fast slow : ℝ → ℝ) (fold start stop : ℝ) (param : Parameters) (path : ℝ → Plane)
    (flow : GraphEvolution) : Prop where
  before : start < 0
  after : 0 < stop
  paths : ∀ᶠ data in 𝓝 (param, path 0), ClockPath fast slow fold start stop data (flow data)
  center : EqOn (flow (param, path 0)) path (Icc start stop)
  regular : ∀ time ∈ Icc start stop, ContDiffAt ℝ ∞ (fun data => flow data time) (param, path 0)
  joint : ∀ time ∈ Ioo start stop, ContDiffAt ℝ ∞
    (fun pair : ℝ × Parameters × Plane => flow pair.2 pair.1) (time, param, path 0)
  volume : ∀ time ∈ Icc start stop, let linear := fderiv ℝ (fun point => flow (param, point) time) (path 0)
    I41.det2 (linear (1, 0)) (linear (0, 1)) = clockVolume fast slow fold param path time

variable {fast slow : ℝ → ℝ} {fold height lower upper start stop time : ℝ}
  {data : Parameters × Plane} {param : Parameters} {path : ℝ → Plane} {flow : GraphEvolution}

theorem ClockPath.first (sol : ClockPath fast slow fold start stop data path)
    (zero : (0 : ℝ) ∈ Icc start stop) (mem : time ∈ Icc start stop) : (path time).1 = data.2.1 + time := by
  have valid := uIcc_subset_Icc zero mem
  have cont := (sol.regular.fst).mono valid
  have step : ∀ clock ∈ Ioo (min 0 time) (max 0 time),
      HasDerivWithinAt (fun arg => (path arg).1) (1 : ℝ) (Ioi clock) clock := by
    intro clock inside
    have here : clock ∈ Ioo start stop := ⟨(le_min zero.1 mem.1).trans_lt inside.1,
      inside.2.trans_le (max_le zero.2 mem.2)⟩
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt clock
      (sol.equation clock here)).hasDerivWithinAt
  have result := intervalIntegral.integral_eq_sub_of_hasDeriv_right cont (f' := fun _ => (1 : ℝ)) step
    intervalIntegrable_const
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, sol.initial] at result
  linarith

theorem triangular_derivative {motion : Plane → Plane} {point : Plane} {volume : ℝ}
    (reg : DifferentiableAt ℝ motion point)
    (clock : ∀ᶠ input in 𝓝 point, (motion input).1 = input.1 + time)
    (jac : I41.det2 (fderiv ℝ motion point (1, 0)) (fderiv ℝ motion point (0, 1)) = volume) :
    HasDerivAt (fun value => (motion (point.1, value)).2) volume point.2 := by
  have one : HasFDerivAt (fun input => (motion input).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) point :=
    (hasFDerivAt_fst.add_const time).congr_of_eventuallyEq clock
  have row := reg.hasFDerivAt.fst.unique one
  have high : (fderiv ℝ motion point (1, 0)).1 = 1 := DFunLike.congr_fun row (1, 0)
  have low : (fderiv ℝ motion point (0, 1)).1 = 0 := DFunLike.congr_fun row (0, 1)
  rw [I41.det2, high, low, one_mul, mul_zero, sub_zero] at jac
  exact (reg.hasFDerivAt.snd.comp_hasDerivAt point.2
    ((hasDerivAt_const point.2 point.1).prodMk (hasDerivAt_id' point.2))).congr_deriv jac

theorem GraphFlow.fiber (patch : GraphFlow fast slow fold start stop param path flow) (mem : time ∈ Icc start stop) :
    HasDerivAt (fun value => (flow (param, (path 0).1, value) time).2)
      (clockVolume fast slow fold param path time) (path 0).2 := by
  have lift : ContDiffAt ℝ ∞ (fun point : Plane => (param, point)) (path 0) := contDiffAt_const.prodMk contDiffAt_id
  refine triangular_derivative (time := time) (motion := fun point => flow (param, point) time)
    (((patch.regular time mem).comp _ lift).differentiableAt (by simp)) ?_ (patch.volume time mem)
  filter_upwards [lift.continuousAt.tendsto.eventually patch.paths] with input valid
  exact valid.first ⟨patch.before.le, patch.after.le⟩ mem

theorem graph_flow (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (before : start < 0) (after : 0 < stop)
    (inside : ∀ time ∈ Icc start stop, (param, path time) ∈ domain slow fold)
    (eq : Follows (fun state => rhs fast slow fold (param, state)) path (Icc start stop)) :
    ∃ flow, GraphFlow fast slow fold start stop param path flow := by
  have opened := domain_open control
  have smooth := rhs_smooth shape control
  have within := fun time mem => (eq time mem).hasDerivWithinAt (s := Icc start stop)
  obtain ⟨solution⟩ := I41.exists_parametricODESolution before.le after.le opened smooth inside rfl within
  have order := before.le.trans after.le
  let evolve : GraphEvolution := fun input clock => solution.solMap input (I41.clampIcc start stop order clock)
  have value (input : Parameters × Plane) (clock : ℝ) (mem : clock ∈ Icc start stop) :
      evolve input clock = solution.solMap input ⟨clock, mem⟩ := by
    simp [evolve, I41.clampIcc, projIcc_of_mem order mem]
  refine ⟨evolve, before, after, ?_, fun clock mem => (value _ clock mem).trans (solution.solMap_self _), ?_, ?_, ?_⟩
  · filter_upwards [solution.solMap_zero, solution.solMap_derivWithin, solution.solMap_mem]
      with input initial diff safe
    have ode (clock : ℝ) (mem : clock ∈ Icc start stop) : HasDerivWithinAt (evolve input)
        (rhs fast slow fold (input.1, evolve input clock)) (Icc start stop) clock := by
      rw [value input clock mem]
      exact diff order ⟨clock, mem⟩
    refine ⟨(value input _ ⟨before.le, after.le⟩).trans (initial before.le after.le),
      HasDerivWithinAt.continuousOn ode, fun _ mem => (ode _ (Ioo_subset_Icc_self mem)).hasDerivAt
      (Icc_mem_nhds mem.1 mem.2), ?_⟩
    intro clock mem
    rw [value input clock mem]
    exact safe _
  · intro clock _
    exact (I41.evalCLM (E := Plane) (I41.clampIcc start stop order clock)).contDiff.contDiffAt.comp _
      solution.contDiff_solMap
  · exact fun _ mem => I41.parametricODESolution_joint_contDiffAt before after opened smooth inside rfl within solution mem
  · intro clock mem linear
    have same : linear = fderiv ℝ (fun point => solution.solMap (param, point) ⟨clock, mem⟩) (path 0) := by
      unfold linear
      rw [show (fun point => evolve (param, point) clock) = _ from funext fun point => value (param, point) clock mem]
    rw [same]
    exact I41.liouville_formula before.le after.le opened smooth inside solution mem

end LongestPeriod.Passage
