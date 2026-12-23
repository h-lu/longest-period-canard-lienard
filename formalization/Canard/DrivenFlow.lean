module

public import Canard.I41Flow

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory I41
open scoped ContDiff
namespace LongestPeriod.Driven

abbrev Window := Icc (0 : ℝ) 1

abbrev Signal (Space : Type) [TopologicalSpace Space] := C(Window, Space)

abbrev Data (Param Input State : Type) [TopologicalSpace Input] := Param × Signal Input × State

def clamp := clampIcc 0 1 zero_le_one

theorem clamp_mem {time : ℝ} (mem : time ∈ Window) : (clamp time : ℝ) = time :=
  clampIcc_of_mem zero_le_one mem

theorem clamp_coe (time : Window) : clamp time = time := Subtype.ext (clamp_mem time.2)

theorem clamp_cont : Continuous clamp := continuous_clampIcc ..

variable {Param Input State : Type}
  [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [NormedAddCommGroup Input] [NormedSpace ℝ Input]
  [NormedAddCommGroup State] [NormedSpace ℝ State]

abbrev Total (Param Input State : Type) [TopologicalSpace Input] [TopologicalSpace State] :=
  Data Param Input State × Signal State

def join : Total Param Input State →L[ℝ] Param × Signal (Input × State) :=
  let data := ContinuousLinearMap.fst ℝ (Data Param Input State) (Signal State)
  let state := ContinuousLinearMap.snd ℝ (Data Param Input State) (Signal State)
  let inputs := (ContinuousLinearMap.snd ℝ Param (Signal Input × State)).comp data
  let drive := (ContinuousLinearMap.fst ℝ (Signal Input) State).comp inputs
  let bias := (ContinuousLinearMap.fst ℝ Param (Signal Input × State)).comp data
  bias.prod (((ContinuousLinearMap.inl ℝ Input State).compLeftContinuous ℝ Window).comp drive +
    ((ContinuousLinearMap.inr ℝ Input State).compLeftContinuous ℝ Window).comp state)

theorem join_apply (pair : Total Param Input State) (time : Window) :
    (join pair).2 time = (pair.1.2.1 time, pair.2 time) := by
  change (pair.1.2.1 time, (0 : State)) + ((0 : Input), pair.2 time) = _
  simp

def seed : Total Param Input State →L[ℝ] Signal State :=
  let data := ContinuousLinearMap.fst ℝ (Data Param Input State) (Signal State)
  let inputs := (ContinuousLinearMap.snd ℝ Param (Signal Input × State)).comp data
  (constCLM Window).comp ((ContinuousLinearMap.snd ℝ (Signal Input) State).comp inputs)

def pathProj : Total Param Input State →L[ℝ] Signal State :=
  ContinuousLinearMap.snd ℝ _ _

omit [NormedSpace ℝ Param] [NormedSpace ℝ Input] [NormedSpace ℝ State] in
theorem in_tube {tube : Set (Param × Input × State)} (opened : IsOpen tube)
    {pair : Total Param Input State} (inside : ∀ time, (pair.1.1, pair.1.2.1 time, pair.2 time) ∈ tube) :
    ∀ᶠ other in 𝓝 pair, ∀ time, (other.1.1, other.1.2.1 time, other.2 time) ∈ tube := by
  let graph := fun point : Total Param Input State × Window =>
    (point.1.1.1, point.1.1.2.1 point.2, point.1.2 point.2)
  have cont : Continuous graph := continuous_fst.fst.fst.prodMk
    ((continuous_fst.fst.snd.fst.eval continuous_snd).prodMk (continuous_fst.snd.eval continuous_snd))
  have covers : {pair} ×ˢ (univ : Set Window) ⊆ graph ⁻¹' tube := by
    rintro ⟨other, time⟩ ⟨(rfl : other = pair), _⟩
    exact inside time
  obtain ⟨region, _, regionOpen, _, member, all, valid⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (opened.preimage cont) covers
  filter_upwards [regionOpen.mem_nhds (member rfl)] with other near time
  exact valid (show (other, time) ∈ _ from ⟨near, all (mem_univ time)⟩)

def integral : Signal State →L[ℝ] Signal State := volterraInt (a := 0) (b := 1) le_rfl zero_le_one

def residual (field : Param × Input × State → State) (pair : Total Param Input State) :=
  pathProj pair - seed pair - integral (nemytskiiMap field (join pair))

def IntegralCurve (field : Param × Input × State → State) (tube : Set (Param × Input × State))
    (data : Data Param Input State) (path : Signal State) : Prop :=
  (∀ time, (data.1, data.2.1 time, path time) ∈ tube) ∧
    ∀ time : Window, path time = data.2.2 + ∫ clock in (0 : ℝ)..(time : ℝ),
      field (data.1, data.2.1 (clamp clock), path (clamp clock))

variable {field : Param × Input × State → State} {tube : Set (Param × Input × State)}
  {data : Data Param Input State} {path : Signal State}

theorem residual_zero (smooth : ContDiffOn ℝ ∞ field tube)
    (inside : ∀ time, (data.1, data.2.1 time, path time) ∈ tube) :
    residual field (data, path) = 0 ↔ IntegralCurve field tube data path := by
  have cont : Continuous fun time => field ((join (data, path)).1, (join (data, path)).2 time) :=
    smooth.continuousOn.comp_continuous (continuous_const.prodMk (join (data, path)).2.continuous)
      (fun time => by rw [join_apply]; exact inside time)
  have value : ∀ time, nemytskiiMap field (join (data, path)) time =
      field (data.1, data.2.1 time, path time) := fun time => by
    simp only [nemytskiiMap, dite_eq_left cont, ContinuousMap.coe_mk, join_apply]; rfl
  have point (time : Window) : residual field (data, path) time = 0 ↔ path time = data.2.2 +
      ∫ clock in (0 : ℝ)..(time : ℝ), field (data.1, data.2.1 (clamp clock), path (clamp clock)) := by
    change path time - data.2.2 - (∫ clock in (0 : ℝ)..(time : ℝ),
      nemytskiiMap field (join (data, path)) (clamp clock)) = 0 ↔ _
    simp only [value, sub_sub, sub_eq_zero]
  exact ⟨fun eq => ⟨inside, fun time => (point time).mp (by rw [eq]; rfl)⟩,
    fun curve => ContinuousMap.ext fun time => (point time).mpr (curve.2 time)⟩

variable [CompleteSpace State]

theorem invertible (jac : Signal ((Param × Input × State) →L[ℝ] State)) :
    ((pathProj - seed - integral ∘L (applyProdCLM jac ∘L join)) ∘L
      ContinuousLinearMap.inr ℝ (Data Param Input State) (Signal State)).IsInvertible := by
  let inc := (ContinuousLinearMap.inr ℝ Param (Input × State)).comp (ContinuousLinearMap.inr ℝ Input State)
  let coeff : Signal (State →L[ℝ] State) :=
    ⟨fun time => (jac time).comp inc, jac.continuous.clm_comp continuous_const⟩
  have partialEq : (pathProj - seed - integral ∘L (applyProdCLM jac ∘L join)) ∘L
      ContinuousLinearMap.inr ℝ (Data Param Input State) (Signal State) =
      ContinuousLinearMap.id ℝ (Signal State) - integral ∘L mulCLM coeff := by
    refine ContinuousLinearMap.ext fun change => ?_
    change change - constCLM Window 0 - integral (applyProdCLM jac (join (0, change))) =
      change - integral (mulCLM coeff change)
    rw [map_zero, sub_zero]
    congr 2
    refine ContinuousMap.ext fun time => ?_
    rw [applyProdCLM_apply, join_apply]
    rfl
  rw [partialEq]
  exact isInvertible_id_sub_volterra_mul le_rfl zero_le_one coeff

theorem superposition_chain {Start Middle Finish : Type}
    [NormedAddCommGroup Start] [NormedSpace ℝ Start]
    [NormedAddCommGroup Middle] [NormedSpace ℝ Middle]
    [NormedAddCommGroup Finish] [NormedSpace ℝ Finish]
    (source : Start →L[ℝ] Finish) (arg : Start →L[ℝ] Middle) (op : Finish →L[ℝ] Finish)
    {point : Start} {rates : Middle → Finish} {jac : Middle →L[ℝ] Finish}
    (super : ContDiffAt ℝ ∞ rates (arg point)) (diff : HasFDerivAt rates jac (arg point)) :
    ContDiffAt ℝ ∞ (fun pair => source pair - op (rates (arg pair))) point ∧
    HasFDerivAt (fun pair => source pair - op (rates (arg pair))) (source - op ∘L (jac ∘L arg)) point := by
  exact ⟨source.contDiff.contDiffAt.sub (op.contDiff.contDiffAt.comp point
    (super.comp (f := arg) point arg.contDiff.contDiffAt)),
    source.hasFDerivAt.sub (op.hasFDerivAt.comp point (diff.comp (f := arg) point arg.hasFDerivAt))⟩

theorem regular_of_superposition {point : Total Param Input State}
    {rates : Param × Signal (Input × State) → Signal State}
    {jac : Signal ((Param × Input × State) →L[ℝ] State)}
    (super : ContDiffAt ℝ ∞ rates (join point))
    (diff : HasFDerivAt rates (applyProdCLM jac) (join point)) :
    let equation := fun pair => pathProj pair - seed pair - integral (rates (join pair))
    ContDiffAt ℝ ∞ equation point ∧ (fderiv ℝ equation point ∘L
      ContinuousLinearMap.inr ℝ (Data Param Input State) (Signal State)).IsInvertible := by
  intro equation
  obtain ⟨smooth, derived⟩ := superposition_chain (point := point) (rates := rates)
    (pathProj - seed) join integral super diff
  refine ⟨smooth, ?_⟩
  rw [show fderiv ℝ equation point = _ from derived.fderiv]
  exact invertible jac

theorem regular (opened : IsOpen tube) (smooth : ContDiffOn ℝ ∞ field tube)
    (inside : ∀ time, (data.1, data.2.1 time, path time) ∈ tube) :
    ContDiffAt ℝ ∞ (residual field) (data, path) ∧
    (fderiv ℝ (residual field) (data, path) ∘L
      ContinuousLinearMap.inr ℝ (Data Param Input State) (Signal State)).IsInvertible := by
  let point := join (data, path)
  have safe : ∀ time, (point.1, point.2 time) ∈ tube := fun time => by
    unfold point; rw [join_apply]; exact inside time
  have : Nonempty Window := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have agree : ∀ᶠ pair in 𝓝 point, ∀ time,
      nemytskiiMap field pair time = field (pair.1, pair.2 time) :=
    nemytskiiMap_eventuallyEq_of_continuous (lam₀ := point.1) (u₀ := point.2)
      fun time => ⟨tube, opened.mem_nhds (safe time), smooth.continuousOn⟩
  have super := contDiffAt_nemytskii_top opened smooth safe agree
  have diff := hasFDerivAt_nemytskii (lam₀ := point.1) (u₀ := point.2) (f := field) (G := nemytskiiMap field)
    (fun time => (smooth.contDiffAt (opened.mem_nhds (safe time))).of_le (by simp)) agree
  rw [applyProdL_apply] at diff
  exact regular_of_superposition (point := (data, path)) (rates := nemytskiiMap field)
    (jac := nemytskiiMap (fderiv ℝ field) point) super diff

theorem solve [CompleteSpace Param] [CompleteSpace Input] (opened : IsOpen tube)
    (smooth : ContDiffOn ℝ ∞ field tube) (reference : IntegralCurve field tube data path) :
    ∃ solution : Data Param Input State → Signal State,
      solution data = path ∧ ContDiffAt ℝ ∞ solution data ∧
      ∀ᶠ other in 𝓝 data, IntegralCurve field tube other (solution other) := by
  obtain ⟨regularity, invertible⟩ := regular opened smooth reference.1
  have pos : (∞ : ℕ∞ω) ≠ 0 := by simp
  let solution := regularity.implicitFunction pos invertible
  have atCenter : solution data = path := regularity.implicitFunction_apply_self pos invertible
  have depends : ContDiffAt ℝ ∞ solution data := regularity.contDiffAt_implicitFunction pos invertible
  have tends : Tendsto (fun other => (other, solution other)) (𝓝 data) (𝓝 (data, path)) := by
    rw [← atCenter]; exact tendsto_id.prodMk_nhds depends.continuousAt
  refine ⟨solution, atCenter, depends, ?_⟩
  filter_upwards [tends.eventually (in_tube (pair := (data, path)) opened reference.1),
    regularity.eventually_apply_implicitFunction pos invertible] with other inside eq
  exact (residual_zero smooth inside).mp (eq.trans ((residual_zero smooth reference.1).mpr reference))

end LongestPeriod.Driven
