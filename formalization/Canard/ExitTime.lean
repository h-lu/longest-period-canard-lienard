module

public import Canard.FoldPassage

@[expose] public section
noncomputable section
open Filter Set Topology Metric MeasureTheory
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index}

theorem moving_integral_one {rates : Index → ℝ → ℝ} {stops : Index → ℝ} {pole : ℝ}
    (positive : 0 < pole) (ends : Tendsto stops along (𝓝 pole))
    (regular : ∀ᶠ idx in along, ContinuousOn (rates idx) (Icc 0 (stops idx)))
    (bounded : ∀ᶠ idx in along, ∀ time ∈ Icc 0 (stops idx), |rates idx time| ≤ 2)
    (localLimit : ∀ cut ∈ Ico 0 pole, TendstoUniformlyOn rates (fun _ => 1) along (Icc 0 cut)) :
    Tendsto (fun idx => ∫ time in (0 : ℝ)..stops idx, rates idx time) along (𝓝 pole) := by
  apply Metric.tendsto_nhds.mpr
  intro tolerance pos
  obtain ⟨cut, after, before⟩ := exists_between (max_lt_iff.mpr ⟨positive, sub_lt_self pole
    (show 0 < tolerance / 8 by positivity)⟩)
  obtain ⟨above, close⟩ := max_lt_iff.mp after
  let error := tolerance / 4 / pole
  have small : 0 < error := by unfold error; positivity
  filter_upwards [regular, bounded, ends.eventually_const_lt before,
    ends.eventually_lt_const (lt_add_of_pos_right _ (show 0 < tolerance / 8 by positivity)),
    tendstoUniformlyOn_iff.mp (localLimit cut ⟨above.le, before⟩) _ small]
    with idx cont bound long short uniform
  have first := (cont.mono (Icc_subset_Icc_right long.le)).intervalIntegrable_of_Icc (μ := volume) above.le
  have second := (cont.mono (Icc_subset_Icc_left above.le)).intervalIntegrable_of_Icc (μ := volume) long.le
  have left := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := cut)
    (f := fun time => rates idx time - 1) (C := error) (fun time mem => by
      rw [uIoc_of_le above.le] at mem
      rw [← dist_eq_norm, dist_comm]
      exact (uniform time (Ioc_subset_Icc_self mem)).le)
  rw [intervalIntegral.integral_sub first (intervalIntegrable_const), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_pos above] at left
  have right := intervalIntegral.norm_integral_le_of_norm_le_const (a := cut) (b := stops idx)
    (f := rates idx) (C := 2) (fun time mem => by
      rw [uIoc_of_le long.le] at mem
      exact bound time ⟨above.le.trans mem.1.le, mem.2⟩)
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr long)] at right
  have firstSmall := (mul_lt_mul_of_pos_left before small).trans_eq
    (show error * pole = tolerance / 4 from div_mul_cancel₀ _ positive.ne')
  rw [Real.dist_eq, ← intervalIntegral.integral_add_adjacent_intervals first second]
  obtain ⟨leftLow, leftHigh⟩ := abs_le.mp left
  obtain ⟨rightLow, rightHigh⟩ := abs_le.mp right
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

namespace Passage

variable {fast slow reference : ℝ → ℝ} {fold height lower upper cut pole : ℝ}
  {deltas biases bounds initials stops : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem ExitFamily.density_limit (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (model : RegularPole reference pole) (initial : Tendsto initials along (𝓝 (reference 0)))
    (inside : cut ∈ Ico 0 pole) :
    TendstoUniformlyOn (fun idx time => (speed slow fold (inner (deltas idx) (biases idx)) (paths idx time))⁻¹)
      (fun _ => 1) along (Icc 0 cut) := by
  have tracks := family.tracks shape control units model initial inside
  have low := family.small.mul initial
  have high := family.small.mul (tracks.2.tendsto_at (right_mem_Icc.mpr inside.1))
  rw [zero_mul] at low high
  let sample := fun pair : Plane => (pair.1 - slow (fold + pair.2))⁻¹
  have cont : ContinuousAt sample (0, 0) := by
    have := control.smooth.continuous
    exact (continuousAt_fst.sub (this.continuousAt.comp (f := fun pair : Plane => fold + pair.2)
      (continuousAt_const.add continuousAt_snd))).inv₀ (by simp [units.2])
  have value : sample (0, 0) = 1 := by simp [sample, units.2]
  apply tendstoUniformlyOn_iff.mpr
  intro tolerance pos
  obtain ⟨radius, width, works⟩ := Metric.continuousAt_iff.mp cont tolerance pos
  filter_upwards [family.positive, family.solutions, tracks.1, Metric.tendsto_nhds.mp family.biasSmall _ width,
    Metric.tendsto_nhds.mp low _ width, Metric.tendsto_nhds.mp high _ width]
    with idx delta exit long bias first last
  intro time mem
  have member : time ∈ Icc 0 (stops idx) := ⟨mem.1, mem.2.trans long.le⟩
  have left := exit.rising.monotoneOn (left_mem_Icc.mpr exit.pos.le) member mem.1
  have right := exit.rising.monotoneOn member ⟨inside.1, long.le⟩ mem.2
  rw [exit.first] at left
  have close : dist (biases idx, deltas idx * paths idx time) ((0, 0) : Plane) < radius := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨bias, ?_⟩
    rw [Real.dist_eq, sub_zero] at first last ⊢
    exact abs_lt.mpr ⟨(abs_lt.mp first).1.trans_le (mul_le_mul_of_nonneg_left left delta.le),
      (mul_le_mul_of_nonneg_left right delta.le).trans_lt (abs_lt.mp last).2⟩
  have near := works close
  rw [value, dist_comm] at near
  exact near

theorem ExitFamily.elapsed_limit (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (model : RegularPole reference pole) (initial : Tendsto initials along (𝓝 (reference 0))) :
    Tendsto (fun idx => elapsed slow fold (deltas idx) (biases idx) (paths idx) 0 (stops idx)) along (𝓝 pole) := by
  refine moving_integral_one (rates := fun idx time => (speed slow fold (inner (deltas idx) (biases idx))
    (paths idx time))⁻¹) model.positive (family.stop_limit shape control units model initial) ?_ ?_
    (fun _ inside => family.density_limit shape control units model initial inside)
  · filter_upwards [family.boxes, family.solutions] with idx box exit
    have cont := HasDerivAt.continuousOn exit.equation
    have smooth := control.smooth.continuous
    apply ContinuousOn.inv₀
    · unfold speed inner; fun_prop
    · exact fun _ mem => ((show (0 : ℝ) < 1/2 by norm_num).trans_le (box.drift _ (exit.bounded mem)).1).ne'
  · filter_upwards [family.boxes, family.solutions] with idx box exit
    intro time mem
    have bound := (box.drift _ (exit.bounded mem)).1
    have pos := (show (0 : ℝ) < 1/2 by norm_num).trans_le bound
    rw [abs_of_pos (inv_pos.mpr pos), inv_le_iff_one_le_mul₀ pos]
    linarith

end Passage
end LongestPeriod
