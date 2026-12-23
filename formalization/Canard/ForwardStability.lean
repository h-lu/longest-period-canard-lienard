module

public import Canard.ForwardFold

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff NNReal
namespace LongestPeriod.Passage

def heightBox (fold height port width : ℝ) :=
  Icc (-width) width ×ˢ Icc 0 (height + 1) ×ˢ Icc (2 * fold) port

def heightSpeed (fast slow : ℝ → ℝ) (state : ℝ × Plane) :=
  (state.2.1 - fast state.2.2) / (state.1 - slow state.2.2)

def heightField (fast slow : ℝ → ℝ) (eps : ℝ) (state : ℝ × Plane) : ℝ × Plane :=
  (0, 1, heightSpeed fast slow state / eps)

structure HeightControl (fast slow : ℝ → ℝ) (fold height port : ℝ) where
  width : ℝ
  size : ℝ≥0
  span : ℝ
  wide : 0 < width
  nonneg : 0 ≤ span
  lip : LipschitzOnWith size (heightSpeed fast slow) (heightBox fold height port width)
  bounded : ∀ state ∈ heightBox fold height port width, |heightSpeed fast slow state| ≤ span

variable {fast slow curve other : ℝ → ℝ}
  {fold height lower upper port eps bias target cut finish second last begin stop level : ℝ}

theorem height_control (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (here : port ∈ Ioo fold 0) : Nonempty (HeightControl fast slow fold height port) := by
  have order : 2 * fold ≤ port := by linarith [shape.negative, here.1]
  obtain ⟨point, mem, max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr order) control.smooth.continuous.continuousOn
  have neg := (control.sign control.zero_in control.zero _).1 (mem.2.trans_lt here.2)
  let width := -slow point / 2
  have pos : 0 < width := by unfold width; linarith
  let domain := heightBox fold height port width
  have smooth : ContDiffOn ℝ ∞ (heightSpeed fast slow) domain := by
    have one := shape.smooth
    have two := control.smooth
    unfold heightSpeed
    apply ContDiffOn.fun_div (by fun_prop) (by fun_prop)
    intro state active
    have below : slow state.2.2 ≤ slow point := max active.2.2
    have left := active.1.1
    unfold width at left
    exact (sub_pos.mpr (by linarith : slow state.2.2 < state.1)).ne'
  have compact : IsCompact domain := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨size, lip⟩ := smooth.exists_lipschitzOnWith (by simp)
    ((convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..))) compact
  obtain ⟨span, bound⟩ := compact.exists_bound_of_continuousOn smooth.continuousOn
  exact ⟨width, size, |span|, pos, abs_nonneg _, lip, fun _ valid => (bound _ valid).trans (le_abs_self _)⟩

theorem HeightControl.lipschitz (box : HeightControl fast slow fold height port) (pos : 0 < eps) :
    LipschitzOnWith (box.size / eps.toNNReal) (heightField fast slow eps) (heightBox fold height port box.width) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro first valid next inside
  simp only [heightField, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, NNReal.coe_div, Real.coe_toNNReal eps pos.le]
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (box.lip.dist_le_mul first valid next inside) pos.le

namespace Forward

variable (arc : Forward fast slow fold height port eps bias cut finish curve)
  (next : Forward fast slow fold height port eps target second last other)
  (box : HeightControl fast slow fold height port)
include arc

theorem follows : Follows (heightField fast slow eps) (fanPath bias curve) (Icc cut finish) := by
  intro point mem
  apply ((hasDerivAt_const point bias).prodMk ((hasDerivAt_id' point).prodMk (arc.equation _ mem))).congr_deriv
  simp only [approachRate, heightField, heightSpeed, fanPath, graph, div_div, mul_comm eps]

theorem mapped (tiny : |bias| ≤ box.width) :
    MapsTo (fanPath bias curve) (Icc cut finish) (heightBox fold height port box.width) :=
  fun _ mem => ⟨abs_le.mp tiny, ⟨arc.start.1.trans mem.1, mem.2.trans arc.terminal.2⟩, arc.bounds mem⟩

include next

theorem hit_gap (shape : H1 fast fold height) (neg : port < 0) :
    |finish - last| ≤ |curve (min finish last) - other (min finish last)| := by
  rcases le_total finish last with earlier | later
  · rw [min_eq_left earlier, abs_sub_comm finish, abs_of_nonneg (sub_nonneg.mpr earlier), arc.last]
    exact (next.remaining shape neg ⟨arc.terminal.1, earlier⟩).trans (le_abs_self _)
  · rw [min_eq_right later, abs_of_nonneg (sub_nonneg.mpr later), next.last, abs_sub_comm (curve last)]
    exact (arc.remaining shape neg ⟨next.terminal.1, later⟩).trans (le_abs_self _)

theorem distance (tiny : |bias| ≤ box.width) (near : |target| ≤ box.width)
    (early : cut ≤ begin) (later : second ≤ begin) (when : begin ≤ level)
    (one : level ≤ finish) (two : level ≤ last) :
    |curve level - other level| ≤ max |bias - target| |curve begin - other begin| *
      Real.exp (box.size * (level - begin) / eps) := by
  have first := Icc_subset_Icc early one
  have final := Icc_subset_Icc later two
  have front : Follows (heightField fast slow eps) (fanPath bias curve) (Icc begin level) :=
    fun _ mem => arc.follows _ (first mem)
  have back : Follows (heightField fast slow eps) (fanPath target other) (Icc begin level) :=
    fun _ mem => next.follows _ (final mem)
  have result := front.forward_bound back (box.lipschitz arc.positive)
    (fun _ mem => arc.mapped box tiny (first mem)) (fun _ mem => next.mapped box near (final mem))
    (left_mem_Icc.mpr when) (right_mem_Icc.mpr when) when
  simp only [fanPath, graph, Prod.dist_eq, dist_self, max_eq_right (abs_nonneg (_ : ℝ)), Real.dist_eq,
    NNReal.coe_div, Real.coe_toNNReal eps arc.positive.le, div_mul_eq_mul_div] at result
  exact (le_max_right _ _).trans result

theorem same_cut (shape : H1 fast fold height) (neg : port < 0) (tiny : |bias| ≤ box.width)
    (near : |target| ≤ box.width) (same : cut = second) :
    |finish - last| ≤ |bias - target| * Real.exp (box.size * (finish - cut) / eps) := by
  subst second
  have after := arc.start.2.trans (le_min arc.after.le next.after.le)
  have result := arc.distance next box tiny near le_rfl le_rfl after (min_le_left ..) (min_le_right ..)
  rw [arc.initial, next.initial, sub_self, abs_zero, max_eq_left (abs_nonneg _)] at result
  refine (arc.hit_gap next shape neg).trans (result.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (abs_nonneg _)))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_left ..) _)
    box.size.coe_nonneg) arc.positive.le

end Forward
end LongestPeriod.Passage
