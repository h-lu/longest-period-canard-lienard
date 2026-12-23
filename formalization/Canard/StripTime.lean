module

public import Canard.AngularTime

@[expose] public section
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace LongestPeriod.Competitor

def stripWeight (eps center width : ℝ) := {pos : ℝ | |pos - center| ≤ width}.indicator (fun _ => eps)

def strip (center width : ℝ) (path : ℝ → Plane) := {time : ℝ | |abscissa path time - center| ≤ width}

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias center duration mass cost direction start stop
  peak west east width : ℝ} {path : ℝ → Plane}

theorem strip_closed (cont : Continuous path) (center width : ℝ) : IsClosed (strip center width path) :=
  isClosed_le (cont.fst.sub continuous_const).abs continuous_const

theorem strip_comp (eps center width : ℝ) (path : ℝ → Plane) :
    (fun time => stripWeight eps center width (abscissa path time)) = (strip center width path).indicator (fun _ => eps) := by
  ext time
  by_cases mem : |abscissa path time - center| ≤ width
  · exact (indicator_of_mem (s := {pos : ℝ | |pos - center| ≤ width}) mem _).trans
      (indicator_of_mem (s := strip center width path) mem (fun _ => eps)).symm
  exact (indicator_of_notMem (s := {pos : ℝ | |pos - center| ≤ width}) mem _).trans
    (indicator_of_notMem (s := strip center width path) mem _).symm

theorem strip_integrable (cont : Continuous path) (eps center width start stop : ℝ) :
    IntervalIntegrable (fun time => stripWeight eps center width (abscissa path time)) volume start stop := by
  rw [strip_comp, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp intervalIntegrable_const).indicator (strip_closed cont center width).measurableSet

namespace Angular
variable (estimate : Angular fast eps center duration mass cost path) (shape : H1 fast fold height)
include estimate shape

theorem stroke_strip (root : slow center = bias) (sol : Solves (field fast slow eps bias) path)
    (stroke : Stroke fast duration start stop direction path) (order : start ≤ stop) (nonneg : 0 ≤ width) :
    mass * (∫ time in start..stop, stripWeight eps center width (abscissa path time)) ≤
      √eps * π + cost * (2 * width) := by
  have closed := strip_closed sol.continuous center width
  rw [strip_comp, intervalIntegral.integral_of_le order, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator closed.measurableSet, setIntegral_const, smul_eq_mul]
  have compact := (isCompact_Icc (a := start) (b := stop)).inter_right closed
  have positive := estimate.positive
  have big := estimate.upper
  by_cases any : (Icc start stop ∩ strip center width path).Nonempty
  · obtain ⟨first, ⟨early, before⟩, minimum⟩ := compact.exists_isMinOn any continuous_id.continuousOn
    obtain ⟨last, ⟨late, after⟩, maximum⟩ := compact.exists_isMaxOn any continuous_id.continuousOn
    have ordered : first ≤ last := minimum ⟨late, after⟩
    have covered : Icc start stop ∩ strip center width path ⊆ Icc first last := fun _ inside =>
      ⟨minimum inside, maximum inside⟩
    have volumeBound := measureReal_mono (μ := volume) covered measure_Icc_lt_top.ne
    rw [volume_real_Icc_of_le ordered] at volumeBound
    have costBound := estimate.time_bound shape root sol (stroke.restrict early late) ordered
    have distance : |abscissa path last - abscissa path first| ≤ 2 * width := by
      have one : |abscissa path first - center| ≤ width := before
      have two : |abscissa path last - center| ≤ width := after
      rw [abs_sub_comm] at one
      exact (abs_sub_le _ center _).trans (by linarith)
    have paid := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right volumeBound positive.le) estimate.lower.le
    linarith [mul_le_mul_of_nonneg_left distance big.le]
  rw [not_nonempty_iff_eq_empty.mp any, measureReal_empty, zero_mul, mul_zero]
  positivity

theorem strip_bound (turns : Turns fast slow eps bias center duration peak west east path) (nonneg : 0 ≤ width) :
    (∫ time in (0 : ℝ)..duration, stripWeight eps center width (abscissa path time)) ≤
      3 * (π + 2 * cost) / mass * (width + √eps) := by
  have one := estimate.stroke_strip shape turns.root turns.sol turns.first_stroke turns.outward.inside.1.le nonneg
  have two := estimate.stroke_strip shape turns.root turns.sol turns.second_stroke turns.ordered.le nonneg
  have three := estimate.stroke_strip shape turns.root turns.sol turns.third_stroke turns.inward.inside.2.le nonneg
  have integrable := strip_integrable turns.sol.continuous eps center width
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable 0 east) (integrable east duration),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable 0 west) (integrable west east),
    div_mul_eq_mul_div, le_div_iff₀ estimate.lower]
  linarith [mul_nonneg pi_pos.le nonneg, mul_nonneg estimate.upper.le (sqrt_nonneg eps)]

end Angular

theorem strip_time (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ size > 0, ∀ᶠ eps in 𝓝[>] 0, ∀ bias ∈ Icc lower upper, ∀ center, slow center = bias →
      ∀ trace duration, Cycle (field fast slow eps bias) trace duration → ∀ width > 0,
        periodIntegral (field fast slow eps bias) trace duration (stripWeight eps center width) ≤
          size * (width + √eps) := by
  obtain ⟨mass, positive, cost, large, all⟩ := angular_uniform shape control
  refine ⟨3 * (π + 2 * cost) / mass, by positivity, ?_⟩
  filter_upwards [all, self_mem_nhdsWithin] with eps ready pos
  intro bias member center root trace duration cycle width wide
  obtain ⟨curve, top, first, last, image, turns⟩ := turns_exist shape control pos member root cycle
  rw [cycle.integral_eq ((smooth_field shape.smooth control.smooth eps bias).of_le (by simp)) _ turns.sol image]
  exact (ready bias member _ _ _ _ _ _ turns).strip_bound shape turns wide.le

end LongestPeriod.Competitor
