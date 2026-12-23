module

public import Canard.FoldBox

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

theorem BoxRegular.rising_exit {flow : ℝ → ℝ → ℝ} {bound initial : ℝ}
    (regular : BoxRegular flow 0 (1 + 4 * bound) (-bound) bound) (start : |initial| < bound)
    (growth : ∀ time ≥ 0, ∀ coord ∈ Icc (-bound) bound, time / 2 ≤ flow time coord) :
    ∃ path : ℝ → ℝ, ∃ stop > 0, path 0 = initial ∧ path stop = bound ∧ StrictMonoOn path (Icc 0 stop) ∧
      (∀ time ∈ Icc 0 stop, HasDerivAt path (flow time (path time)) time) := by
  have pos := (abs_nonneg _).trans_lt start
  have bounds := neg_le_self pos.le
  let finish := 1 + 4 * bound
  have long : 1 ≤ finish := by unfold finish; linarith
  have order := zero_le_one.trans long
  obtain ⟨path, first, eq, _⟩ := regular.clipped_solution order bounds initial
  have cont := HasDerivAt.continuousOn eq
  have grows (time : ℝ) (inside : time ∈ Icc 0 finish) : time / 2 ≤ deriv path time := by
    rw [(eq time inside).deriv]
    exact growth time inside.1 _ (projIcc _ _ bounds (path time)).property
  have inc : StrictMonoOn path (Icc 0 finish) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cont
    rw [interior_Icc]
    exact fun time mem => (half_pos mem.1).trans_le (grows time (Ioo_subset_Icc_self mem))
  have sub := Icc_subset_Icc (zero_le_one' ℝ) (le_refl finish)
  have steep := (convex_Icc (1 : ℝ) finish).mul_sub_le_image_sub_of_le_deriv (cont.mono sub)
    (fun _ mem => (eq _ (sub (interior_subset mem))).differentiableAt.differentiableWithinAt)
    (C := 1 / 2) (fun time mem => (div_le_div_of_nonneg_right (interior_subset mem).1 (by norm_num)).trans
      (grows time (sub (interior_subset mem)))) 1 (left_mem_Icc.mpr long) finish (right_mem_Icc.mpr long) long
  have later := inc.monotoneOn (left_mem_Icc.mpr order) (sub (left_mem_Icc.mpr long)) zero_le_one
  have reaches : bound ∈ Icc (path 0) (path finish) := by
    rw [first]
    refine ⟨(abs_lt.mp start).2.le, ?_⟩
    unfold finish at steep ⊢
    linarith [(abs_lt.mp start).1]
  obtain ⟨stop, member, last⟩ := intermediate_value_Icc order cont reaches
  have positive := member.1.lt_of_ne fun same => (abs_lt.mp start).2.ne (first.symm.trans (by rwa [same]))
  have rising := inc.mono (Icc_subset_Icc le_rfl member.2)
  refine ⟨path, stop, positive, first, last, rising, ?_⟩
  intro time inside
  have lower := rising.monotoneOn (left_mem_Icc.mpr member.1) inside inside.1
  have upper := rising.monotoneOn inside (right_mem_Icc.mpr member.1) inside.2
  have bounded : path time ∈ Icc (-bound) bound := ⟨by linarith [(abs_lt.mp start).1], upper.trans_eq last⟩
  simpa only [projIcc_of_mem bounds bounded] using eq time ⟨inside.1, inside.2.trans member.2⟩

namespace Passage

structure ExitBox (fast slow : ℝ → ℝ) (fold delta bias bound : ℝ) : Prop where
  curve : ∀ coord, |coord| ≤ bound → phi fast fold (delta * coord) ∈ Icc (2/5) (3/5)
  drift : ∀ coord, |coord| ≤ bound → speed slow fold (inner delta bias) coord ∈ Icc (1/2) (3/2)

structure Departure (fast slow : ℝ → ℝ) (fold delta bias bound initial stop : ℝ) (path : ℝ → ℝ) : Prop where
  start : |initial| < bound
  pos : 0 < stop
  first : path 0 = initial
  last : path stop = bound
  rising : StrictMonoOn path (Icc 0 stop)
  equation : EquationOn fast slow fold (inner delta bias) path (Icc 0 stop)

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias bound initial stop level : ℝ}

theorem exit_boxes (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ radius > 0, ∀ delta bias bound : ℝ, 0 < delta → delta * bound ≤ radius → |bias| ≤ 1/4 →
      ExitBox fast slow fold delta bias bound := by
  obtain ⟨size, pos, within⟩ := fold_neighborhood shape control units
  refine ⟨size / 2, half_pos pos, ?_⟩
  intro delta bias bound width small tiny
  have near (coord : ℝ) (inside : |coord| ≤ bound) : |delta * coord| < size := by
    rw [abs_mul, abs_of_pos width]
    exact (mul_le_mul_of_nonneg_left inside width.le).trans_lt (small.trans_lt (half_lt_self pos))
  refine ⟨fun coord inside => (within _ (near coord inside)).1, ?_⟩
  intro coord inside
  obtain ⟨low, high⟩ := (within _ (near coord inside)).2
  simp only [speed, inner]
  constructor <;> linarith [(abs_le.mp tiny).1, (abs_le.mp tiny).2]

theorem ExitBox.regular (box : ExitBox fast slow fold delta bias bound)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (stop : ℝ) :
    BoxRegular (slope fast slow fold (inner delta bias)) 0 stop (-bound) bound := by
  have first := shape.phi_smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have second := control.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  unfold BoxRegular Function.uncurry slope
  refine ContDiffOn.fun_div ?_ ?_ ?_
  · unfold numerator; fun_prop
  · unfold speed; fun_prop
  · intro pair inside
    exact ((show (0 : ℝ) < 1/2 by norm_num).trans_le (box.drift _ (abs_le.mpr inside.2)).1).ne'

theorem ExitBox.growth (box : ExitBox fast slow fold delta bias bound)
    {coord : ℝ} (nonneg : 0 ≤ level) (inside : |coord| ≤ bound) :
    level / 2 + coord ^ 2 / 4 ≤ slope fast slow fold (inner delta bias) level coord := by
  have drift := box.drift _ inside
  have pos := (show (0 : ℝ) < 1/2 by norm_num).trans_le drift.1
  rw [slope, le_div_iff₀ pos]
  apply (mul_le_mul_of_nonneg_left drift.2 (by positivity : 0 ≤ level/2 + coord^2/4)).trans
  simp only [numerator, inner]
  nlinarith [mul_le_mul_of_nonneg_left (box.curve _ inside).1 (sq_nonneg coord)]

theorem departure_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : ExitBox fast slow fold delta bias bound) (start : |initial| < bound) :
    ∃ path : ℝ → ℝ, ∃ stop, Departure fast slow fold delta bias bound initial stop path := by
  obtain ⟨path, stop, pos, first, last, rising, eq⟩ := (box.regular shape control _).rising_exit start
    (fun _ nonneg _ inside => (le_add_of_nonneg_right (by positivity)).trans (box.growth nonneg (abs_le.mpr inside)))
  exact ⟨path, stop, start, pos, first, last, rising, eq⟩

theorem Departure.bounded (departure : Departure fast slow fold delta bias bound initial stop path)
    (member : level ∈ Icc 0 stop) : |path level| ≤ bound := by
  apply abs_le.mpr
  have before := departure.rising.monotoneOn (left_mem_Icc.mpr departure.pos.le) member member.1
  have after := departure.rising.monotoneOn member (right_mem_Icc.mpr departure.pos.le) member.2
  rw [departure.first] at before
  exact ⟨(abs_lt.mp departure.start).1.le.trans before, after.trans_eq departure.last⟩

theorem Departure.tail (departure : Departure fast slow fold delta bias bound initial stop path)
    (box : ExitBox fast slow fold delta bias bound) (member : level ∈ Icc 0 stop) (large : 0 < path level) :
    stop - level ≤ 4 / path level := by
  have sub := Icc_subset_Icc member.1 (le_refl stop)
  have pos : ∀ time ∈ Icc level stop, 0 < path time := fun _ mem =>
    large.trans_le (departure.rising.monotoneOn member (sub mem) mem.1)
  have diff := fun time mem => (departure.equation time (sub mem)).fun_inv (pos time mem).ne'
  have rate (time : ℝ) (mem : time ∈ Icc level stop) : deriv (fun point => (path point)⁻¹) time ≤ -1/4 := by
    rw [(diff time mem).deriv, div_le_iff₀ (pow_pos (pos time mem) 2)]
    linarith [box.growth (sub mem).1 (departure.bounded (sub mem)), (sub mem).1]
  have estimate := (convex_Icc level stop).image_sub_le_mul_sub_of_deriv_le (HasDerivAt.continuousOn diff)
    (fun _ mem => (diff _ (interior_subset mem)).differentiableAt.differentiableWithinAt)
    (fun time mem => rate time (interior_subset mem)) level (left_mem_Icc.mpr member.2)
    stop (right_mem_Icc.mpr member.2) member.2
  rw [div_eq_mul_inv]
  linarith [inv_pos.mpr (pos stop (right_mem_Icc.mpr member.2))]

end Passage
end LongestPeriod
