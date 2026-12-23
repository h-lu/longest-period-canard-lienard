module

public import Canard.SmoothWindow

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Outlet
open Passage

abbrev State := ℝ × Plane
abbrev Flow := ℝ × State → ℝ → State

def zone (slow : ℝ → ℝ) := {data : ℝ × State | 0 < data.1 - slow data.2.2.1}

def system (fast slow : ℝ → ℝ) (delta : ℝ) (data : ℝ × State) : State :=
  (1, (data.2.1 - fast data.2.2.1) / (delta ^ 3 * (data.1 - slow data.2.2.1)), density slow data.1 data.2.2.1)

def launch (port : ℝ) (data : Plane) : ℝ × State := (data.2, data.1, port, 0)

def read (flow : Flow) (port : ℝ) (data : Plane) (level : ℝ) :=
  (flow (launch port data) (level - data.1)).2

structure StrokeAt (fast slow : ℝ → ℝ) (start port delta bias exit : ℝ) (path : ℝ → ℝ) : Prop where
  order : start < exit
  hit : path exit = port
  safe : ∀ level ∈ Icc start exit, 0 < bias - slow (path level)
  equation : ∀ level ∈ Icc start exit, HasDerivAt path (approachRate fast slow (delta ^ 3) bias path level) level

variable {fast slow path : ℝ → ℝ} {fold height lower upper start port cut size delta bias exit level left right time
    radius price : ℝ} {data : Plane} {flow : Flow}

theorem Controlled.stroke (arc : Controlled fast slow fold height start cut size delta bias exit radius price path) :
    StrokeAt fast slow start (fold + cut) delta bias exit path :=
  ⟨arc.order, arc.hit, fun _ mem => arc.speed mem, arc.equation⟩

theorem zone_open (control : H2 slow fold lower upper) : IsOpen (zone slow) :=
  isOpen_lt continuous_const (continuous_fst.sub (control.smooth.continuous.comp continuous_snd.snd.fst))

theorem system_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < delta) :
    ContDiffOn ℝ ∞ (system fast slow delta) (zone slow) := by
  have := shape.smooth
  have := control.smooth
  intro point inside
  have good : 0 < point.1 - slow point.2.2.1 := inside
  unfold system density
  exact (show ContDiffAt ℝ ∞ _ point by fun_prop (disch := positivity)).contDiffWithinAt

theorem StrokeAt.clock (arc : StrokeAt fast slow start port delta bias exit path)
    (control : H2 slow fold lower upper) : ∃ cost : ℝ → ℝ, cost exit = 0 ∧
    ∀ level ∈ Icc start exit, HasDerivAt cost (density slow bias (path level)) level := by
  have reg : ContinuousOn (fun level => density slow bias (path level)) (Icc start exit) :=
    (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn
      (HasDerivAt.continuousOn arc.equation))).inv₀ (fun _ mem => (arc.safe _ mem).ne')
  let clipped := fun level => density slow bias (path (projIcc start exit arc.order.le level))
  have cont : Continuous clipped := reg.comp_continuous continuous_projIcc.subtype_val
    (fun level => (projIcc start exit arc.order.le level).property)
  refine ⟨fun level => ∫ time in exit..level, clipped time, intervalIntegral.integral_same, ?_⟩
  intro point mem
  apply (intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
    (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt).congr_deriv
  simp [clipped, projIcc_of_mem arc.order.le mem]

theorem StrokeAt.window (arc : StrokeAt fast slow start port delta bias exit path) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (pos : 0 < delta) :
    ∃ left < start - exit, ∃ right > 0, ∃ flow : Flow,
      (∀ level ∈ Icc start exit, (read flow port (exit, bias) level).1 = path level) ∧
      ∀ᶠ input in 𝓝 (launch port (exit, bias)), Runs (system fast slow delta) (zone slow) left right flow input ∧
        ∀ time ∈ Ioo left right, ContDiffAt ℝ ∞ (fun pair : ℝ × ℝ × State => flow pair.2 pair.1) (time, input) := by
  obtain ⟨cost, zero, diff⟩ := arc.clock control
  let reference := fun time => (exit + time, path (exit + time), cost (exit + time))
  have here : (0 : ℝ) ∈ Icc (start - exit) 0 := ⟨sub_nonpos.mpr arc.order.le, le_rfl⟩
  have inside (point : ℝ) (mem : point ∈ Icc (start - exit) 0) : exit + point ∈ Icc start exit :=
    ⟨by linarith [mem.1], by linarith [mem.2]⟩
  have sol : Follows (fun state => system fast slow delta (bias, state)) reference (Icc (start - exit) 0) := by
    intro point mem
    have lift := (hasDerivAt_id' point).const_add exit
    have eq := (arc.equation _ (inside _ mem)).prodMk (diff _ (inside _ mem))
    apply (lift.prodMk (eq.scomp _ lift)).congr_deriv
    simp only [one_smul]; rfl
  obtain ⟨left, right, flow, patch⟩ := smooth_window (zone_open control) (system_smooth shape control pos) here
    (param := bias) (path := reference) (fun _ mem => arc.safe _ (inside _ mem)) sol
  have init : (bias, reference 0) = launch port (exit, bias) := by simp [reference, launch, arc.hit, zero]
  refine ⟨left, patch.before, right, patch.after, flow, ?_, init ▸ patch.nearby⟩
  intro point mem
  rw [read, ← init, patch.center (show point - exit ∈ Icc (start - exit) 0 from
    ⟨sub_le_sub_right mem.1 _, sub_nonpos.mpr mem.2⟩)]
  simp [reference]

end LongestPeriod.Outlet
