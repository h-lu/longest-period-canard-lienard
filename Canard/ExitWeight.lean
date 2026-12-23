module

public import Canard.UpperIntegral

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {rates : Index → ℝ → ℝ} {stops : Index → ℝ}
  {pole bound value : ℝ}

theorem moving_integral_constant (positive : 0 < pole) (ends : Tendsto stops along (𝓝 pole))
    (regular : ∀ᶠ idx in along, ContinuousOn (rates idx) (Icc 0 (stops idx)))
    (bounded : ∀ᶠ idx in along, ∀ time ∈ Icc 0 (stops idx), |rates idx time| ≤ bound)
    (test : ∀ cut ∈ Ico 0 pole, ∀ sub : Filter Index, sub ≤ along → ∀ points : Index → ℝ,
      (∀ᶠ idx in sub, points idx ∈ Icc 0 cut) → Tendsto (fun idx => rates idx (points idx)) sub (𝓝 value)) :
    Tendsto (fun idx => ∫ time in (0 : ℝ)..stops idx, rates idx time) along (𝓝 (pole * value)) := by
  let size := |bound| + |value| + 1
  have pos : 0 < size := by unfold size; positivity
  let adjusted := fun idx time => 1 + (rates idx time - value) / size
  have cont : ∀ᶠ idx in along, ContinuousOn (adjusted idx) (Icc 0 (stops idx)) :=
    regular.mono fun _ good => continuousOn_const.add ((good.sub continuousOn_const).div_const _)
  have small : ∀ᶠ idx in along, ∀ time ∈ Icc 0 (stops idx), |adjusted idx time| ≤ 2 := by
    filter_upwards [bounded] with idx good
    intro time mem
    apply (abs_add_le _ _).trans
    rw [abs_one, abs_div, abs_of_pos pos]
    have num := (abs_sub _ _).trans (add_le_add_left ((good _ mem).trans (le_abs_self _)) |value|)
    have ratio := (div_le_one pos).mpr (num.trans (lt_add_one _).le)
    linarith
  have uniform (cut : ℝ) (inside : cut ∈ Ico 0 pole) :
      TendstoUniformlyOn adjusted (fun _ => 1) along (Icc 0 cut) := by
    apply uniform_of_selection isCompact_Icc continuousOn_const
    intro sub finer _ points active _ _ _
    simpa only [sub_self, zero_div, add_zero] using
      ((((test cut inside sub finer points active).sub_const value).div_const size).const_add 1)
  have main := (((moving_integral_one positive ends cont small uniform).sub ends).mul_const size).add
    (ends.mul_const value)
  rw [sub_self, zero_mul, zero_add] at main
  apply main.congr'
  filter_upwards [regular, ends.eventually_const_lt positive] with idx good long
  have ok := good.intervalIntegrable_of_Icc (μ := volume) long.le
  have fixed : IntervalIntegrable (fun _ => value) volume 0 (stops idx) := intervalIntegrable_const
  dsimp only [adjusted]
  rw [intervalIntegral.integral_add intervalIntegrable_const ((ok.sub fixed).div_const _),
    intervalIntegral.integral_div, intervalIntegral.integral_sub ok fixed, intervalIntegral.integral_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul, mul_one, add_sub_cancel_left,
    div_mul_cancel₀ _ pos.ne', sub_add_cancel]

namespace Passage

variable {fast slow weight : ℝ → ℝ} {fold height lower upper eta radius : ℝ}
  {deltas biases bases caps bounds : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem ThroughFold.weighted_exit
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (regular : Continuous weight) :
    Tendsto (fun idx => ∫ time in (0 : ℝ)..stops idx,
      integrand slow weight fold (deltas idx) (biases idx) (paths idx) time) along (𝓝 (Airy.airyPole * weight fold)) := by
  obtain ⟨size, all⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (regular.continuousOn (s := Icc (fold - radius) (fold + radius)))
  refine moving_integral_constant (bound := 2 * |size|) airy_pole.positive
    (passage.stop_limit shape control units) ?_ ?_ ?_
  · filter_upwards [passage.departure.solutions, passage.departure.boxes] with idx exit box
    exact integrand_continuous control regular (HasDerivAt.continuousOn exit.equation)
      (fun _ mem => (show (0 : ℝ) < 1/2 by norm_num).trans_le (box.drift _ (exit.bounded mem)).1)
  · filter_upwards [passage.departure.solutions, passage.departure.boxes, passage.departure.positive, passage.fixed]
      with idx exit box pos fixed
    intro time mem
    have bounded := exit.bounded mem
    have good := (box.drift _ bounded).1
    have safe := (show (0 : ℝ) < 1/2 by norm_num).trans_le good
    have small : |deltas idx * paths idx time| ≤ radius := by
      rw [abs_mul, abs_of_pos pos]
      exact (mul_le_mul_of_nonneg_left bounded pos.le).trans_eq fixed
    have place : fold + deltas idx * paths idx time ∈ Icc (fold - radius) (fold + radius) :=
      ⟨by linarith [(abs_le.mp small).1], by linarith [(abs_le.mp small).2]⟩
    have bound : |(speed slow fold (inner (deltas idx) (biases idx)) (paths idx time))⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr safe), inv_le_iff_one_le_mul₀ safe]
      linarith
    rw [integrand, weighted, abs_mul, mul_comm]
    exact mul_le_mul bound ((all _ place).trans (le_abs_self _)) (abs_nonneg _) (by norm_num)
  · intro cut inside sub finer points active
    have initial := passage.initial_limit shape control units
    have tracks := passage.departure.tracks shape control units airy_pole initial inside
    have low := passage.departure.small.mul initial
    have high := passage.departure.small.mul (tracks.2.tendsto_at (right_mem_Icc.mpr inside.1))
    rw [zero_mul] at low high
    have order : ∀ᶠ idx in sub, deltas idx * paths idx 0 ≤ deltas idx * paths idx (points idx) ∧
        deltas idx * paths idx (points idx) ≤ deltas idx * paths idx cut := by
      filter_upwards [active, tracks.1.filter_mono finer, passage.departure.positive.filter_mono finer,
        passage.departure.solutions.filter_mono finer] with idx mem long pos exit
      have here : points idx ∈ Icc 0 (stops idx) := ⟨mem.1, mem.2.trans long.le⟩
      exact ⟨mul_le_mul_of_nonneg_left (exit.rising.monotoneOn (left_mem_Icc.mpr exit.pos.le) here mem.1) pos.le,
        mul_le_mul_of_nonneg_left (exit.rising.monotoneOn here ⟨inside.1, long.le⟩ mem.2) pos.le⟩
    have coord := (tendsto_of_tendsto_of_tendsto_of_le_of_le' (low.mono_left finer) (high.mono_left finer)
      (order.mono fun _ pair => pair.1) (order.mono fun _ pair => pair.2)).const_add fold
    rw [add_zero] at coord
    have toward := ((regular.tendsto fold).comp coord).mul (((passage.departure.biasSmall.mono_left finer).sub
      ((control.smooth.continuous.tendsto fold).comp coord)).inv₀ (by simp [units.2]))
    rw [zero_sub, units.2, inv_one, mul_one] at toward
    exact toward

end Passage
end LongestPeriod
