module

public import Canard.SingleSwing
public import Canard.ReturnMap

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias center duration : ℝ}
  {trace : Set Plane} {path : ℝ → Plane}

theorem H2.identify (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper)
    (root : slow center = bias) (point : ℝ) : slow point = bias ↔ point = center := by
  obtain ⟨unique, _, _, eq⟩ := control.root bias member
  exact (eq center).mp root ▸ eq point

theorem Cycle.nonstationary {rhs : Plane → Plane} (cycle : Cycle rhs trace duration) (smooth : ContDiff ℝ 1 rhs)
    {point : Plane} (mem : point ∈ trace) : rhs point ≠ 0 := by
  obtain ⟨curve, sol, rfl, nonconst, least⟩ := cycle
  obtain ⟨time, rfl⟩ := mem
  exact Solves.regular smooth sol least.1 nonconst time

namespace Competitor

def abscissa (path : ℝ → Plane) (time : ℝ) := (path time).1

def altitude (path : ℝ → Plane) (time : ℝ) := (path time).2

def displacement (center : ℝ) (path : ℝ → Plane) (time : ℝ) := abscissa path time - center

def elevation (fast : ℝ → ℝ) (center : ℝ) (path : ℝ → Plane) (time : ℝ) := altitude path time - fast center

theorem AxisRule.lowest {horizontal vertical : ℝ → ℝ} {time : ℝ}
    (rule : AxisRule horizontal vertical) (zero : horizontal time = 0) (least : ∀ point, vertical time ≤ vertical point) :
    vertical time < 0 := by
  have condition := rule.crosses _ zero
  by_contra! bad
  have dir := condition.1.trans_gt (bad.lt_of_ne condition.2.symm)
  have side : ∀ᶠ point in 𝓝[>] time, 0 < horizontal point := by
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos dir zero).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with point sign (after : time < point)
    exact sign_eq_one_iff.mp (sign.trans (sign_pos (sub_pos.mpr after)))
  obtain ⟨endpoint, high, positive⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp side
  have step : time < endpoint := high
  have falls := strictAntiOn_of_deriv_neg (convex_Icc time endpoint) rule.level.continuousOn (by
    rw [interior_Icc]
    exact fun point mem => rule.downward point (positive mem))
  exact (falls (left_mem_Icc.mpr step.le) (right_mem_Icc.mpr step.le) step).not_ge (least _)

variable (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < eps)
  (member : bias ∈ Icc lower upper) (root : slow center = bias)
  (cycle : Cycle (field fast slow eps bias) trace duration)
include shape control positive member root cycle

theorem axes (sol : Solves (field fast slow eps bias) path) (image : range path = trace) :
    AxisRule (displacement center path) (elevation fast center path) := by
  refine ⟨sol.continuous.fst.sub continuous_const, sol.continuous.snd.sub continuous_const, ?_, ?_, ?_⟩
  · intro time zero
    have same : (path time).1 = center := sub_eq_zero.mp zero
    have diff : deriv (displacement center path) time = (path time).2 - fast (path time).1 :=
      ((sol.horizontal time).sub_const center).deriv
    rw [diff, same]
    refine ⟨rfl, ?_⟩
    intro flat
    have nonzero := cycle.nonstationary ((smooth_field shape.smooth control.smooth eps bias).of_le (by simp))
      (show path time ∈ trace from image ▸ mem_range_self time)
    apply nonzero
    rw [field, same, root, sub_self, mul_zero, show (path time).2 - fast center = 0 from flat]
    rfl
  · intro time west
    rw [show deriv (elevation fast center path) time = _ from ((sol.vertical time).sub_const (fast center)).deriv]
    exact mul_pos positive (sub_pos.mpr ((control.sign member root _).1 (sub_neg.mp west)))
  intro time east
  rw [show deriv (elevation fast center path) time = _ from ((sol.vertical time).sub_const (fast center)).deriv]
  exact mul_neg_of_pos_of_neg positive (sub_neg.mpr ((control.sign member root _).2 (sub_pos.mp east)))

theorem bottom_hit : ∃ point ∈ trace, point.1 = center ∧ point.2 < fast center := by
  obtain ⟨point, mem, least⟩ := cycle.compact.exists_isMinOn cycle.nonempty continuous_snd.continuousOn
  obtain ⟨curve, sol, image, begin, _⟩ := cycle.through mem
  have low (time : ℝ) : (curve 0).2 ≤ (curve time).2 := by
    rw [begin]
    exact least (show curve time ∈ trace from image ▸ mem_range_self time)
  have minimal : IsLocalMin (altitude curve) 0 := Eventually.of_forall low
  have drift := minimal.hasDerivAt_eq_zero (sol.vertical 0)
  have same := (control.identify member root _).mp (sub_eq_zero.mp ((mul_eq_zero.mp drift).resolve_left positive.ne')).symm
  have below := (axes shape control positive member root cycle sol image).lowest (time := 0) (sub_eq_zero.mpr same)
    (fun time => sub_le_sub (low time) le_rfl)
  exact ⟨curve 0, begin.symm ▸ mem, same, sub_neg.mp below⟩

theorem highest_bottom : ∃ point ∈ trace, point.1 = center ∧ point.2 < fast center ∧
    ∀ other ∈ trace, other.1 = center → other.2 < fast center → other.2 ≤ point.2 := by
  have compact := (cycle.compact.inter_right (isClosed_eq continuous_fst (continuous_const (y := center)))).inter_right
    (isClosed_le continuous_snd (continuous_const (y := fast center)))
  obtain ⟨low, mem, first, second⟩ := bottom_hit shape control positive member root cycle
  obtain ⟨point, ⟨⟨inside, coord⟩, level⟩, high⟩ := compact.exists_isMaxOn ⟨low, ⟨mem, first⟩, second.le⟩
    continuous_snd.continuousOn
  refine ⟨point, inside, coord, lt_of_le_of_ne level ?_, fun other valid eq lt => high ⟨⟨valid, eq⟩, lt.le⟩⟩
  intro flat
  apply cycle.nonstationary ((smooth_field shape.smooth control.smooth eps bias).of_le (by simp)) inside
  change point.1 = center at coord
  rw [field, coord, root, flat, sub_self, sub_self, mul_zero]
  rfl

end Competitor
end LongestPeriod
