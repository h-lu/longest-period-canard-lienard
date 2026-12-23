module

public import Canard.ExitBoundary
public import Canard.FiberJet

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def MixedControl (order : ℕ) (value : Plane → Plane) (point : Plane) (bound : ℝ) : Prop :=
  ContDiffAt ℝ order value point ∧ ∀ index ≤ order, ‖iteratedFDeriv ℝ index value point‖ ≤ bound

def PureControl (basis : Airy.Basis) (order : ℕ) (value : Plane → Plane) (point : Plane) (tolerance : ℝ) : Prop :=
  ∀ index ≤ order, dist (iteratedDeriv index (fun coord => value (coord, point.2)) point.1)
    (iteratedDeriv index (limitingPair basis) point.1) < tolerance

def reorder (readout : ExitBase × Plane → Plane) (point : (ExitBase × ℝ) × ℝ) :=
  readout (point.1.1, point.2, point.1.2)

variable {fast slow : ℝ → ℝ} {fold height lower upper radius initial : ℝ}
  {signal : ℝ → ExitBase} {readout : ExitBase × Plane → Plane}

namespace ExitChart

variable (chart : ExitChart fast slow fold radius initial signal readout)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (units : Normalized fast slow fold) (basis : Airy.Basis) (zone : ExitZone fast slow fold radius)
include chart

theorem joint : Tendsto (fun arg : ExitInput => (signal arg.1, arg.2))
    (𝓝 (0, initial, 0)) (𝓝 (signal 0, initial, (0 : ℝ))) :=
  ((chart.continuous.comp continuous_fst).prodMk continuous_snd).tendsto _

theorem reordered : ContDiffAt ℝ ∞ (reorder readout) ((signal 0, 0), initial) :=
  chart.smooth.comp (f := fun arg : (ExitBase × ℝ) × ℝ => (arg.1.1, arg.2, arg.1.2))
    ((signal 0, 0), initial) (by fun_prop)

include shape control zone

theorem mixed (order : ℕ) : ∃ bound : ℝ, ∀ᶠ data in 𝓝 ((0, initial, 0) : ExitInput), 0 < data.1 →
    MixedControl order (departureValue fast slow fold radius data.1) data.2 bound := by
  let norms := fun index (arg : ExitBase × Plane) => ‖iteratedFDeriv ℝ index (fiber readout arg.1) arg.2‖
  let base : ExitBase × Plane := (signal 0, initial, 0)
  obtain ⟨size, large⟩ := ((finite_Iic order).image (fun index => norms index base)).bddAbove
  have bounds : ∀ᶠ arg in 𝓝 base, ∀ index ∈ Iic order, norms index arg < size + 1 := by
    refine (eventually_all_finite (finite_Iic order)).mpr ?_
    intro index mem
    have limit : Tendsto (norms index) (𝓝 base) (𝓝 (norms index base)) :=
      (fiber_jet chart.smooth index).continuousAt.tendsto.norm
    exact limit.eventually_lt_const ((large (mem_image_of_mem _ mem)).trans_lt (lt_add_one _))
  refine ⟨size + 1, ?_⟩
  filter_upwards [chart.local_value shape control zone, chart.joint.eventually bounds,
    chart.joint.eventually (fiber_local chart.smooth order)] with data eq bounded smooth pos
  have same : departureValue fast slow fold radius data.1 =ᶠ[𝓝 data.2] fiber readout (signal data.1) := eq pos
  refine ⟨smooth.congr_of_eventuallyEq same, ?_⟩
  intro index mem
  rw [(same.iteratedFDeriv ℝ index).eq_of_nhds]
  exact (bounded index mem).le

include units basis

theorem pure_limit (index : ℕ) :
    Tendsto (fun data : ExitInput => iteratedDeriv index
      (fun coord => readout (signal data.1, coord, data.2.2)) data.2.1) (𝓝 (0, initial, 0))
      (𝓝 (iteratedDeriv index (limitingPair basis) initial)) := by
  have arranged : Tendsto (fun arg : ExitInput => ((signal arg.1, arg.2.2), arg.2.1))
      (𝓝 (0, initial, 0)) (𝓝 ((signal 0, (0 : ℝ)), initial)) :=
    (chart.joint.fst_nhds.prodMk_nhds chart.joint.snd_nhds.snd_nhds).prodMk_nhds chart.joint.snd_nhds.fst_nhds
  have same := chart.boundary shape control units basis zone.positive zone.zero_box
  rw [← same.iteratedDeriv_eq index]
  exact (fiber_iterated chart.reordered index).continuousAt.tendsto.comp arranged

theorem pure (order : ℕ) {tolerance : ℝ} (pos : 0 < tolerance) :
    ∀ᶠ data in 𝓝 ((0, initial, 0) : ExitInput), 0 < data.1 →
    PureControl basis order (departureValue fast slow fold radius data.1) data.2 tolerance := by
  have smooth : ContDiff ℝ ∞ (limitingPair basis) := basis.exit_smooth.prodMk basis.exit_smooth
  have close : ∀ᶠ data in 𝓝 ((0, initial, 0) : ExitInput), ∀ index ∈ Iic order,
      dist (iteratedDeriv index (fun coord => readout (signal data.1, coord, data.2.2)) data.2.1)
        (iteratedDeriv index (limitingPair basis) data.2.1) < tolerance := by
    refine (eventually_all_finite (finite_Iic order)).mpr ?_
    intro index _
    have limit := chart.pure_limit shape control units basis zone index
    have model := (smooth.continuous_iteratedDeriv index (by simp)).tendsto initial
    exact (limit.dist (model.comp chart.joint.snd_nhds.fst_nhds)).eventually_lt_const (by rwa [dist_self])
  filter_upwards [chart.local_value shape control zone, close] with data eq near positive index mem
  have inject : Tendsto (fun coord => (coord, data.2.2)) (𝓝 data.2.1) (𝓝 data.2) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have same : (fun coord => departureValue fast slow fold radius data.1 (coord, data.2.2)) =ᶠ[𝓝 data.2.1]
      (fun coord => readout (signal data.1, coord, data.2.2)) := (eq positive).comp_tendsto inject
  rw [same.iteratedDeriv_eq index]
  exact near index mem

end ExitChart
end LongestPeriod.Passage
