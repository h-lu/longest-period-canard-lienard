module

public import Canard.BackwardFold

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

structure Forward (fast slow : ℝ → ℝ) (fold height port eps bias cut finish : ℝ) (curve : ℝ → ℝ) : Prop where
  positive : 0 < eps
  start : cut ∈ Icc 0 height
  terminal : finish ∈ Icc (height + 2 * eps) (height + 1)
  initial : curve cut = fold
  last : curve finish = port
  bounds : MapsTo curve (Icc cut finish) (Icc (2 * fold) port)
  drift : ∀ level ∈ Icc cut finish, bias - slow (curve level) ∈ Icc (1/2) (3/2)
  equation : ∀ level ∈ Icc cut finish, HasDerivAt curve (approachRate fast slow eps bias curve level) level

variable {Index : Type*} {along : Filter Index} {fast slow curve path : ℝ → ℝ}
  {fold height lower upper port eta radius delta eps bias cut finish stop bound level : ℝ}
  {deltas biases caps bases bounds stops : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem Entrance.depth_range (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (tiny : Tendsto deltas along (𝓝 0)) :
    ∀ᶠ idx in along, deltas idx * wall (caps idx) ≤ -fold := by
  have small : Tendsto (fun idx => deltas idx ^ 2) along (𝓝 0) := by simpa using tiny.pow 2
  filter_upwards [small.eventually_lt_const entrance.inside.1, entrance.depth, entrance.boxes] with idx near depth box
  refine le_trans (le_of_sq_le_sq ?_ (by positivity)) entrance.narrow
  rw [mul_pow, wall_sq box.nonneg, mul_pow, Real.sq_sqrt entrance.inside.1.le]
  linarith [entrance.inside.1]

theorem Departure.as_height (exit : Departure fast slow fold delta bias bound (path 0) stop path)
    (box : ExitBox fast slow fold delta bias bound) (shape : H1 fast fold height)
    (pos : 0 < delta) (fixed : delta * bound = radius) (mem : level ∈ Icc height (exitAt height delta stop)) :
    let curve := atHeight fold height delta path
    curve level ∈ Icc (fold - radius) (fold + radius) ∧ bias - slow (curve level) ∈ Icc (1/2) (3/2) ∧
    HasDerivAt curve (approachRate fast slow (delta ^ 3) bias curve level) level := by
  let time := -((height - level) / delta ^ 2)
  have inside : time ∈ Icc 0 stop := by
    unfold time
    rw [← neg_div, neg_sub, mem_Icc]
    exact ⟨div_nonneg (sub_nonneg.mpr mem.1) (sq_nonneg _), (div_le_iff₀ (pow_pos pos 2)).mpr (by
      have last := mem.2; unfold exitAt at last; linarith)⟩
  have drift := box.drift _ (exit.bounded inside)
  have small : |delta * path time| ≤ radius := by
    rw [abs_mul, abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left (exit.bounded inside) pos.le).trans_eq fixed
  have valid : fold + delta * path time ∈ Icc (fold - radius) (fold + radius) :=
    ⟨by linarith [(abs_le.mp small).1], by linarith [(abs_le.mp small).2]⟩
  refine ⟨valid, drift, ?_⟩
  have diff := (exit.equation _ inside).comp level (((hasDerivAt_id' level).const_sub height).div_const (delta ^ 2)).neg
  apply ((diff.const_mul delta).const_add fold).congr_deriv
  have den := (show (0 : ℝ) < 1/2 by norm_num).trans_le drift.1
  simp only [approachRate, atHeight, shape.fold_expand, slope, numerator, inner, speed, time] at den ⊢
  field_simp
  ring

theorem ThroughFold.forward
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (here : fold + radius ∈ Ioo fold 0) :
    ∀ᶠ idx in along, Forward fast slow fold height (fold + radius) (deltas idx ^ 3) (biases idx)
      (height - deltas idx ^ 2 * bases idx) (exitAt height (deltas idx) (stops idx))
      (atHeight fold height (deltas idx) (paths idx)) := by
  have tiny := passage.departure.small
  have last := passage.stop_limit shape control units
  have after := ((tiny.const_mul 2).eventually_lt last (by simpa using airy_pole.positive))
  have short : Tendsto (fun idx => deltas idx ^ 2 * stops idx) along (𝓝 0) := by simpa using (tiny.pow 2).mul last
  filter_upwards [passage.entrance.approach shape, passage.entrance.depth_range tiny, passage.entrance.depths,
    passage.entrance.solutions, passage.departure.solutions, passage.departure.boxes, passage.fixed,
    passage.departure.positive, after, short.eventually_lt_const zero_lt_one]
    with idx arc small depths sol exit box fixed pos late brief
  have first := arc.atCut
  have ending : exitAt height (deltas idx) (stops idx) ∈ Icc (height + 2 * deltas idx ^ 3) (height + 1) := by
    unfold exitAt
    exact ⟨by linarith [mul_lt_mul_of_pos_left late (pow_pos pos 2)], by linarith⟩
  have hit : atHeight fold height (deltas idx) (paths idx) (exitAt height (deltas idx) (stops idx)) = fold + radius := by
    simp only [atHeight, exitAt, sub_add_cancel_left, neg_div, mul_div_cancel_left₀ _ (pow_pos pos 2).ne', neg_neg,
      exit.last, fixed]
  have port {point : ℝ} := exit.as_height (level := point) box shape pos fixed
  refine ⟨arc.positive, ⟨arc.inside.1.le.trans first.1, first.2⟩, ending, arc.crosses, hit, ?_, ?_, ?_⟩
  · intro point mem
    rcases le_total point height with early | later
    · have valid := depths _ ⟨first.1.trans mem.1, early⟩
      have size := (sol.above _ valid).trans (wall_mono valid.2)
      have fit := (mul_le_mul_of_nonneg_left size pos.le).trans small
      have low := (mul_le_mul_of_nonneg_left (neg_le_abs _) pos.le).trans fit
      exact ⟨by unfold atHeight; linarith only [low], (arc.last point ⟨mem.1, early⟩).trans here.1.le⟩
    · exact Icc_subset_Icc_left (show 2 * fold ≤ fold - radius by linarith [here.2]) (port ⟨later, mem.2⟩).1
  · intro point mem
    rcases le_total point height with early | later
    · exact arc.drift _ ⟨first.1.trans mem.1, early⟩
    · exact (port ⟨later, mem.2⟩).2.1
  · intro point mem
    rcases le_total point height with early | later
    · exact arc.equation _ ⟨first.1.trans mem.1, early⟩
    · exact (port ⟨later, mem.2⟩).2.2

namespace Forward

variable (arc : Forward fast slow fold height port eps bias cut finish curve)
include arc

theorem after : height < finish := (lt_add_of_pos_right _ (by linarith [arc.positive])).trans_le arc.terminal.1

theorem steep (shape : H1 fast fold height) (neg : port < 0) (mem : level ∈ Icc (height + 2 * eps) finish) :
    1 ≤ deriv curve level := by
  have active : level ∈ Icc cut finish := ⟨arc.start.2.trans (by linarith [mem.1, arc.positive]), mem.2⟩
  have top : fast (curve level) ≤ height := by
    rw [← shape.top]
    rcases le_total (curve level) fold with early | later
    · exact shape.left_mono.monotoneOn early (mem_Iic.mpr le_rfl) early
    · exact shape.mid_anti.antitoneOn (left_mem_Icc.mpr shape.negative.le)
        ⟨later, (arc.bounds active).2.trans neg.le⟩ later
  obtain ⟨lo, hi⟩ := arc.drift _ active
  rw [(arc.equation _ active).deriv, approachRate, le_div_iff₀ (mul_pos arc.positive (by linarith : 0 < bias - slow (curve level)))]
  linarith [mul_le_mul_of_nonneg_left hi arc.positive.le, mem.1, arc.positive]

theorem remaining (shape : H1 fast fold height) (neg : port < 0) (mem : level ∈ Icc (height + 2 * eps) finish) :
    finish - level ≤ port - curve level := by
  have sub : Icc level finish ⊆ Icc cut finish := Icc_subset_Icc_left
    (arc.start.2.trans (by linarith [mem.1, arc.positive]))
  have result := (convex_Icc level finish).mul_sub_le_image_sub_of_le_deriv
    ((HasDerivAt.continuousOn arc.equation).mono sub)
    (fun _ here => (arc.equation _ (sub (interior_subset here))).differentiableAt.differentiableWithinAt)
    (fun _ here => arc.steep shape neg (Icc_subset_Icc_left mem.1 (interior_subset here)))
    _ (left_mem_Icc.mpr mem.2) _ (right_mem_Icc.mpr mem.2) mem.2
  simpa only [one_mul, arc.last] using result

end Forward
end LongestPeriod.Passage
