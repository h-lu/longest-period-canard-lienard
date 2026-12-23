module

public import Canard.OutletChart

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Outlet

def slide (exit bias step change param : ℝ) : Plane := (exit + param * step, bias + param * change)

def moving (arc : Map) (exit bias step change : ℝ) (pair : Plane) := arc (slide exit bias step change pair.1) pair.2

def incoming (arc : Map) (start : ℝ) (data : Plane) := (arc data start).1

def elapsed (arc : Map) (start : ℝ) (data : Plane) := -(arc data start).2

variable {fast slow path : ℝ → ℝ} {fold height lower upper start port cut size delta bias exit radius price step change
    span : ℝ} {arc : Map}

theorem slide_origin (exit bias step change : ℝ) : slide exit bias step change 0 = (exit, bias) := by
  simp [slide]

theorem slide_slope {func : Plane → ℝ} (smooth : ContDiffAt ℝ ∞ func (exit, bias)) (step change : ℝ) :
    deriv (fun param => func (slide exit bias step change param)) 0 = fderiv ℝ func (exit, bias) (step, change) := by
  have diff := (smooth.differentiableAt (by simp)).hasFDerivAt
  rw [← slide_origin exit bias step change] at diff
  exact (diff.comp_hasDerivAt (l := func) (f := slide exit bias step change) 0
    ((affine_diff _ _).prodMk (affine_diff _ _))).deriv.trans (by rw [slide_origin])

namespace Chart
variable (chart : Chart fast slow start port delta bias exit path arc)
include chart

theorem smooth : ∀ᶠ data in 𝓝 (exit, bias),
    ContDiffAt ℝ ∞ (incoming arc start) data ∧ ContDiffAt ℝ ∞ (elapsed arc start) data := by
  have order : start < exit := chart.nearby.self_of_nhds.1.order
  filter_upwards [chart.nearby] with data pair
  have reg := ((pair.2 _ (left_mem_Icc.mpr order.le)).1.comp data (f := fun input => (input, start)) (by fun_prop))
  exact ⟨reg.fst, reg.snd.neg⟩

theorem motion (step change : ℝ) : Motion fast slow start port delta bias exit step change path
    (fun pair => (moving arc exit bias step change pair).1) (fun pair => (moving arc exit bias step change pair).2) := by
  have cont : Continuous (slide exit bias step change) := by unfold slide; fun_prop
  have near := cont.tendsto 0
  rw [slide_origin] at near
  have all := near.eventually chart.nearby
  refine ⟨fun point mem => by simpa only [moving, slide_origin] using chart.center point mem, ?_, ?_, ?_⟩
  · filter_upwards [all] with param data
    exact ⟨congrArg Prod.fst data.1.terminal, congrArg Prod.snd data.1.terminal⟩
  · intro point mem
    filter_upwards [all] with param pair
    have reg := (pair.2 point mem).1.comp (param, point)
      (f := fun data : Plane => (slide exit bias step change data.1, data.2)) (by unfold slide; fun_prop)
    exact ⟨reg.fst, reg.snd⟩
  intro point mem
  filter_upwards [all] with param pair
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt point (pair.2 point mem).2,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt point (pair.2 point mem).2⟩

theorem coordinate (step change : ℝ) :
    horizontal (fun pair => (moving arc exit bias step change pair).1) 0 start =
      fderiv ℝ (incoming arc start) (exit, bias) (step, change) := by
  have order : start < exit := chart.nearby.self_of_nhds.1.order
  exact ((chart.motion step change).base (left_mem_Icc.mpr order.le)).deriv.symm.trans
    (slide_slope chart.smooth.self_of_nhds.1 step change)

theorem cost (step change : ℝ) :
    deriv (fun param => -(moving arc exit bias step change (param, start)).2) 0 =
      fderiv ℝ (elapsed arc start) (exit, bias) (step, change) :=
  slide_slope chart.smooth.self_of_nhds.2 step change

end Chart

structure Budget (slow : ℝ → ℝ) (fold size price start cut span delta bias exit : ℝ) (arc : Map) : Prop where
  entry : |fderiv ℝ (incoming arc start) (exit, bias) (1, 0)| ≤ attenuation span cut delta
  cost : |fderiv ℝ (elapsed arc start) (exit, bias) (1, 0) - density slow bias (fold + cut)| ≤ expense size price * cut
  drift : |fderiv ℝ (incoming arc start) (exit, bias) (0, 1)| ≤ motionBudget size cut
  time : |fderiv ℝ (elapsed arc start) (exit, bias) (0, 1)| ≤ timeBudget size cut price

theorem Controlled.budget (stroke : Controlled fast slow fold height start cut size delta bias exit radius price path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (chart : Chart fast slow start (fold + cut) delta bias exit path arc)
    (pos : 0 < span) (fits : start + 2 * span ≤ height) (late : start + span ≤ exit)
    (thin : (size * delta) ^ 2 ≤ span) (short : 4 * size * delta * (2 * cut ^ 2) ≤ loss span)
    (above : fast (fold + cut) < exit) : Budget slow fold size price start cut span delta bias exit arc := by
  constructor
  · rw [← chart.coordinate]
    exact stroke.washed shape control pos fits late thin short (chart.motion 1 0) above
  · rw [← chart.cost]
    exact stroke.cost_error shape control (chart.motion 1 0) above
  · rw [← chart.coordinate]
    exact stroke.bias_motion shape control (chart.motion 0 1) (left_mem_Icc.mpr stroke.order.le)
  rw [← chart.cost]
  exact stroke.bias_cost shape control (chart.motion 0 1)

end LongestPeriod.Outlet
