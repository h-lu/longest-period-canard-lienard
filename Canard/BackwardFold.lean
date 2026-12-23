module

public import Canard.FoldOrder
public import Canard.BranchVariation

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

theorem backwards_barrier {path rate : ℝ → ℝ} {start stop bound : ℝ} (order : start ≤ stop)
    (diff : ∀ time ∈ Icc start stop, HasDerivAt path (rate time) time)
    (terminal : path stop ≤ bound) (rises : ∀ time ∈ Icc start stop, bound < path time → 0 < rate time) :
    ∀ time ∈ Icc start stop, path time ≤ bound := by
  obtain ⟨point, mem, greatest⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr order) (HasDerivAt.continuousOn diff)
  suffices low : path point ≤ bound from fun _ here => (greatest here).trans low
  by_contra! above
  have before := mem.2.lt_of_ne fun eq => above.not_ge ((congrArg path eq).trans_le terminal)
  have toward := (diff _ mem).tendsto_slope.eventually (lt_mem_nhds (rises _ mem above))
  obtain ⟨later, steep, inside⟩ := ((toward.filter_mono (nhdsGT_le_nhdsNE point)).and (Ioo_mem_nhdsGT before)).exists
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr inside.1), zero_mul] at steep
  exact (sub_pos.mp steep).not_ge (greatest ⟨mem.1.trans inside.1.le, inside.2.le⟩)

namespace Passage

def potential (slow : ℝ → ℝ) (fold bias pos : ℝ) := bias * (pos - fold) - Branch.primitive slow 0 pos

variable {fast slow curve other : ℝ → ℝ} {fold height lower upper start eps bias target cut finish level pos : ℝ}

theorem potential_diff (control : H2 slow fold lower upper) (bias pos : ℝ) :
    HasDerivAt (potential slow fold bias) (bias - slow pos) pos := by
  apply ((((hasDerivAt_id' pos).sub_const fold).const_mul bias).sub
    (Branch.primitive_diff control.smooth.continuous 0 pos)).congr_deriv
  ring

namespace Approach

variable (arc : Approach fast slow fold height start eps bias cut curve)
  (next : Approach fast slow fold height start eps target finish other)
include arc

theorem below (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (mem : level ∈ Icc start cut) : curve level ∈ Icc fold 0 :=
  ⟨arc.first _ mem, (arc.ordered shape control mem).trans (shape.middle_spec
    ⟨arc.inside.1.le.trans mem.1, mem.2.trans arc.atCut.2⟩).1.2⟩

theorem drift_range (mem : level ∈ Icc start cut) (inside : pos ∈ Icc fold (curve level)) :
    bias - slow pos ∈ Icc (1/2) (3/2) := by
  have sub := Icc_subset_Icc mem.1 arc.atCut.2
  have cont := (HasDerivAt.continuousOn arc.equation).mono sub
  obtain ⟨point, here, rfl⟩ := intermediate_value_Icc' mem.2 cont (show pos ∈ Icc (curve cut) (curve level)
    from ⟨arc.crosses.trans_le inside.1, inside.2⟩)
  exact arc.drift _ (sub here)

theorem potential_bounds (control : H2 slow fold lower upper) (mem : level ∈ Icc start cut)
    (inside : pos ∈ Icc fold (curve level)) :
    potential slow fold bias (curve level) - potential slow fold bias pos ∈
      Icc (1/2 * (curve level - pos)) (3/2 * (curve level - pos)) := by
  let domain := Icc pos (curve level)
  have diff (point : ℝ) := potential_diff control bias point
  have cont : Differentiable ℝ (potential slow fold bias) := fun point => (diff point).differentiableAt
  have bounds (point : ℝ) (here : point ∈ interior domain) :
      deriv (potential slow fold bias) point ∈ Icc (1/2) (3/2) := by
    rw [(diff point).deriv]
    exact arc.drift_range mem (Icc_subset_Icc_left inside.1 (interior_subset here))
  have left : pos ∈ domain := left_mem_Icc.mpr inside.2
  have right : curve level ∈ domain := right_mem_Icc.mpr inside.2
  exact ⟨(convex_Icc ..).mul_sub_le_image_sub_of_le_deriv cont.continuous.continuousOn cont.differentiableOn
    (fun point here => (bounds point here).1) _ left _ right inside.2,
    (convex_Icc ..).image_sub_le_mul_sub_of_deriv_le cont.continuous.continuousOn cont.differentiableOn
      (fun point here => (bounds point here).2) _ left _ right inside.2⟩

theorem potential_rate (control : H2 slow fold lower upper) (mem : level ∈ Icc start height) :
    HasDerivAt (fun point => potential slow fold bias (curve point)) ((level - fast (curve level)) / eps) level := by
  apply ((potential_diff control bias _).comp level (arc.equation _ mem)).congr_deriv
  have pos := arc.positive
  have safe : 0 < bias - slow (curve level) := (show (0 : ℝ) < 1/2 by norm_num).trans_le (arc.drift _ mem).1
  unfold approachRate
  field_simp

include next

theorem potential_gap (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (one : level ∈ Icc start cut) (two : level ∈ Icc start finish) (order : other level ≤ curve level) :
    let gap := potential slow fold bias (curve level) - potential slow fold target (other level)
    gap ∈ Icc (1/2 * (curve level - other level) - (-fold) * |bias - target|)
      (3/2 * (curve level - other level) + (-fold) * |bias - target|) := by
  have mem := next.below shape control two
  have bounds := arc.potential_bounds control one ⟨mem.1, order⟩
  have small : |(bias - target) * (other level - fold)| ≤ -fold * |bias - target| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr mem.1), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [mem.2]) (abs_nonneg _)
  obtain ⟨lo, hi⟩ := abs_le.mp small
  obtain ⟨first, last⟩ := bounds
  simp only [potential, mem_Icc] at first last ⊢
  constructor <;> linarith

theorem backwards_upper (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (one : level ∈ Icc start cut) (two : level ∈ Icc start finish) :
    potential slow fold bias (curve start) - potential slow fold target (other start) ≤
      3/2 * |curve level - other level| + (-fold) * |bias - target| := by
  let gap := fun point => potential slow fold bias (curve point) - potential slow fold target (other point)
  let bound := 3/2 * |curve level - other level| + (-fold) * |bias - target|
  have sub : Icc start level ⊆ Icc start height := Icc_subset_Icc_right (one.2.trans arc.atCut.2)
  have diff (point : ℝ) (here : point ∈ Icc start level) :
      HasDerivAt gap ((fast (other point) - fast (curve point)) / eps) point := by
    apply ((arc.potential_rate control (sub here)).sub (next.potential_rate control (sub here))).congr_deriv
    ring
  have last : gap level ≤ bound := by
    rcases le_total (other level) (curve level) with early | late
    · simpa only [gap, bound, abs_of_nonneg (sub_nonneg.mpr early)] using
        (arc.potential_gap next shape control one two early).2
    · have low := (next.potential_gap arc shape control two one late).1
      rw [abs_sub_comm target] at low
      unfold gap bound
      linarith [abs_nonneg (curve level - other level)]
  refine backwards_barrier one.1 diff last ?_ start (left_mem_Icc.mpr one.1)
  intro point here high
  have first := Icc_subset_Icc_right one.2 here
  have second := Icc_subset_Icc_right two.2 here
  have lt : other point < curve point := by
    by_contra! reverse
    have low := (next.potential_gap arc shape control second first reverse).1
    rw [abs_sub_comm target] at low
    unfold gap bound at high
    linarith [abs_nonneg (curve level - other level)]
  exact div_pos (sub_pos.mpr (shape.mid_anti (next.below shape control second) (arc.below shape control first) lt))
    arc.positive

theorem backwards (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (one : level ∈ Icc start cut) (two : level ∈ Icc start finish) :
    |curve start - other start| ≤ 3 * |curve level - other level| + 4 * (-fold) * |bias - target| := by
  have left := left_mem_Icc.mpr arc.atCut.1
  have right := left_mem_Icc.mpr next.atCut.1
  rcases le_total (other start) (curve start) with early | late
  · rw [abs_of_nonneg (sub_nonneg.mpr early)]
    linarith only [(arc.potential_gap next shape control left right early).1, arc.backwards_upper next shape control one two]
  · rw [abs_sub_comm (curve start), abs_of_nonneg (sub_nonneg.mpr late), abs_sub_comm bias, abs_sub_comm (curve level)]
    linarith only [(next.potential_gap arc shape control right left late).1, next.backwards_upper arc shape control two one]

theorem same_cut (shape : H1 fast fold height) (control : H2 slow fold lower upper) (same : cut = finish) :
    |curve start - other start| ≤ 4 * (-fold) * |bias - target| := by
  subst finish
  simpa [arc.crosses, next.crosses] using arc.backwards next shape control
    (right_mem_Icc.mpr arc.atCut.1) (right_mem_Icc.mpr next.atCut.1)

end Approach
end Passage
end LongestPeriod
