module

public import Canard.Transport
public import Canard.Exclusion

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod

def launch (sectionX : ℝ) (data : Plane) : ℝ × Plane := (data.1, sectionX, data.2)

def flight (evolve : Evolution) (sectionX : ℝ) (pair : Plane × ℝ) : Plane :=
  evolve (launch sectionX pair.1) pair.2

def crossingSpeed (fast : ℝ → ℝ) (point : Plane) := point.2 - fast point.1

structure VerticalTransit (evolve : Evolution) (bias time : ℝ) (entry leave : Plane)
    (clock target : Plane → ℝ) : Prop where
  hit : clock (bias, entry.2) = time
  endpoint : target (bias, entry.2) = leave.2
  smooth : ∀ᶠ data in 𝓝 (bias, entry.2), ContDiffAt ℝ ∞ clock data ∧ ContDiffAt ℝ ∞ target data
  arrives : ∀ᶠ data in 𝓝 (bias, entry.2),
    evolve (launch entry.1 data) (clock data) = (leave.1, target data)
  unique : ∀ᶠ pair in 𝓝 ((bias, entry.2), time),
    (flight evolve entry.1 pair).1 = leave.1 ↔ clock pair.1 = pair.2

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias start stop time : ℝ}
  {path : ℝ → Plane} {evolve : Evolution} {clock target : Plane → ℝ}

theorem launch_continuous (sectionX : ℝ) : Continuous (launch sectionX) :=
  continuous_fst.prodMk (continuous_const.prodMk continuous_snd)

theorem launch_base (point : Plane) (bias : ℝ) : launch point.1 (bias, point.2) = (bias, point) := rfl

theorem FlowPatch.near_launch (flow : FlowPatch fast slow eps bias start stop path evolve) :
    ∀ᶠ data in 𝓝 (bias, (path 0).2), Evolves fast slow eps start stop evolve (launch (path 0).1 data) :=
  ((launch_continuous _).tendsto _).eventually flow.paths

theorem FlowPatch.flight_smooth (flow : FlowPatch fast slow eps bias start stop path evolve)
    (inside : time ∈ Ioo start stop) :
    ∀ᶠ pair in 𝓝 ((bias, (path 0).2), time), ContDiffAt ℝ ∞ (flight evolve (path 0).1) pair := by
  have close : Tendsto (fun pair : Plane × ℝ => launch (path 0).1 pair.1) (𝓝 ((bias, (path 0).2), time))
      (𝓝 (bias, path 0)) := ((launch_continuous _).comp continuous_fst).tendsto _
  filter_upwards [close.eventually flow.smooth, continuousAt_snd (Ioo_mem_nhds inside.1 inside.2)]
    with pair smooth member
  exact (smooth pair.2 member).comp pair (f := fun arg : Plane × ℝ => (arg.2, launch (path 0).1 arg.1))
    (by unfold launch; fun_prop)

theorem FlowPatch.transit (flow : FlowPatch fast slow eps bias start stop path evolve)
    (sol : Solves (field fast slow eps bias) path) (inside : time ∈ Ioo start stop)
    (transverse : crossingSpeed fast (path time) ≠ 0) :
    ∃ clock target, VerticalTransit evolve bias time (path 0) (path time) clock target := by
  let input : Plane := (bias, (path 0).2)
  let read := fun pair => (flight evolve (path 0).1 pair).1
  have smooth : ∀ᶠ pair in 𝓝 (input, time), ContDiffAt ℝ ∞ read pair :=
    (flow.flight_smooth inside).mono fun _ cont => cont.fst
  have diff : HasDerivAt (fun tick => read (input, tick)) (crossingSpeed fast (path time)) time := by
    apply (sol.horizontal time).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds inside.1 inside.2] with tick mem
    exact congrArg Prod.fst (flow.center mem)
  obtain ⟨clock, hit⟩ := implicit_section smooth diff transverse
  let target := fun data => (flight evolve (path 0).1 (data, clock data)).2
  have base : flight evolve (path 0).1 (input, time) = path time := flow.center inside
  have readEq : read (input, time) = (path time).1 := congrArg Prod.fst base
  refine ⟨clock, target, hit.center, ?_, ?_, ?_, ?_⟩
  · change (flight evolve (path 0).1 (input, clock input)).2 = _
    rw [hit.center, base]
  · have near : Tendsto (fun data => (data, clock data)) (𝓝 input) (𝓝 (input, time)) := by
      rw [← hit.center]
      exact tendsto_id.prodMk_nhds hit.smooth.self_of_nhds.continuousAt
    filter_upwards [hit.smooth, near.eventually (flow.flight_smooth inside)] with data regular full
    exact ⟨regular, (full.comp data (f := fun arg => (arg, clock arg)) (contDiffAt_id.prodMk regular)).snd⟩
  · exact hit.satisfies.mono fun _ eq => Prod.ext (eq.trans readEq) rfl
  · exact hit.unique.mono fun _ iffHit => (iff_of_eq (congrArg _ readEq.symm)).trans iffHit

theorem VerticalTransit.speed_identity (pass : VerticalTransit evolve bias time (path 0) (path time) clock target)
    (flow : FlowPatch fast slow eps bias start stop path evolve) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (sol : Solves (field fast slow eps bias) path) (inside : time ∈ Ioo start stop) :
    crossingSpeed fast (path time) * deriv (fun level => target (bias, level)) (path 0).2 =
      Real.exp (-(∫ tick in (0 : ℝ)..time, deriv fast (path tick).1)) * crossingSpeed fast (path 0) := by
  let tick := fun level => clock (bias, level)
  let value := fun level => target (bias, level)
  have arg : DifferentiableAt ℝ (fun level => (bias, level)) (path 0).2 := by fun_prop
  obtain ⟨one, two⟩ := pass.smooth.self_of_nhds
  have tickDiff : HasDerivAt tick (deriv tick (path 0).2) (path 0).2 :=
    ((one.differentiableAt (by simp)).comp _ arg).hasDerivAt
  have valueDiff : HasDerivAt value (deriv value (path 0).2) (path 0).2 :=
    ((two.differentiableAt (by simp)).comp _ arg).hasDerivAt
  have startDiff := (hasDerivAt_const (path 0).2 (path 0).1).prodMk (hasDerivAt_id' (path 0).2)
  have moving := flow.moving_diff inside (initial := fun level => ((path 0).1, level))
    (clock := tick) (base := (path 0).2) rfl pass.hit startDiff tickDiff
  have eq : (fun level => ((path time).1, value level)) =ᶠ[𝓝 (path 0).2]
      (fun level => evolve (bias, (path 0).1, level) (tick level)) :=
    (arg.continuousAt.tendsto.eventually pass.arrives).mono fun _ arrive => arrive.symm
  have tangent := (moving.congr_of_eventuallyEq eq).unique ((hasDerivAt_const _ _).prodMk valueDiff)
  have volume := flow.determinant shape control sol inside (0, 1) (deriv tick (path 0).2)
  rw [tangent] at volume
  simpa only [crossingSpeed, I41.det2, field, mul_zero, sub_zero, mul_one] using volume

end LongestPeriod
