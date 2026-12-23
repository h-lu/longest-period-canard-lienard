module

public import Canard.ShallowExit

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

variable {fast slow : ℝ → ℝ} {fold height lower upper cut level port low high room scale : ℝ}
  (sections : Sections fast slow fold height cut level port)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
  (corridor : Central.Corridor fast slow cut low high room)
include shape control corridor

theorem Sections.single_return (scale : ℝ) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias ∈ Icc lower upper, |bias| ≤ scale * eps →
      ∀ start entry bridge travel, sections.middlePart.Accepts level (-start) → sections.rightPart.Accepts entry port →
      Bridge fast slow level port eps bias start entry bridge travel → ∀ orbit duration,
      Cycle (field fast slow eps bias) orbit duration → (bridge ∩ orbit).Nonempty →
      ∃ stop finish path before after,
        sections.Circuit low high eps bias start entry stop finish path before after bridge travel ∧
        duration = Central.time eps cut path + outerTime slow eps bias stop finish before after travel := by
  obtain ⟨radius, good, transport⟩ := corridor.transport shape control (sections.short shape) scale
  have beginEq := middle_principal shape control sections.positive (sections.short shape)
  have endEq := right_principal shape control sections.positive
  filter_upwards [self_mem_nhdsWithin, transport, sections.middlePart.transfer (by simp) beginEq scale good,
    sections.rightPart.transfer (by simp) endEq scale good]
    with eps pos solves middleData rightData bias member small start entry bridge travel first last top orbit duration cycle hit
  obtain ⟨before, stops, beginData, left⟩ := middleData.2 (fun _ => level) (fun _ => -start)
    continuousOn_const continuousOn_const (fun _ _ => first)
  obtain ⟨after, finishes, endData, right⟩ := rightData.2 (fun _ => entry) (fun _ => port)
    continuousOn_const continuousOn_const (fun _ _ => last)
  have inside : bias ∈ Central.window scale eps := abs_le.mp small
  have legs : sections.Legs eps bias start entry (stops bias) (finishes bias) (before bias) (after bias) :=
    ⟨by simpa using left _ inside, by simpa using right _ inside⟩
  have outside := legs.outside top pos (small.trans middleData.1) (small.trans rightData.1)
  obtain ⟨point, here, there⟩ := hit
  have included : point ∈ outerArc level entry (stops bias) (finishes bias) (before bias) (after bias) bridge :=
    Or.inl (Or.inr here)
  obtain ⟨path, closed⟩ := Central.recover_at shape control corridor.toBand pos solves member inside
    (beginData.close _ inside) (endData.close _ inside) outside (legs.avoid top) cycle ⟨point, included, there⟩
  exact ⟨_, _, _, _, _, ⟨top, legs, closed⟩,
    (cycle.common closed.cycle ((smooth_field shape.smooth control.smooth _ _).of_le (by simp)) there (Or.inr included)).2⟩

theorem Sections.return_cost (positive : 0 < scale) :
    ∃ size bend : ℝ, 0 ≤ size ∧ 0 ≤ bend ∧ ∀ᶠ eps : ℝ in 𝓝[>] 0,
      ∀ bias ∈ Icc lower upper, |bias| ≤ scale * eps →
      ∀ start entry bridge travel, sections.middlePart.Accepts level (-start) → sections.rightPart.Accepts entry port →
      Bridge fast slow level port eps bias start entry bridge travel → ∀ orbit duration,
      Cycle (field fast slow eps bias) orbit duration → (bridge ∩ orbit).Nonempty →
      eps * duration ≤ eps * travel + (∫ pos in middle fast fold level..right fast height, clockRate fast slow pos) +
        (entry - height) * (1 / slow (right fast height)) + size * eps + bend * (entry - height) ^ 2 := by
  let weight := fun _ : ℝ => (1 : ℝ)
  obtain ⟨left, _, leftPos, _, begin⟩ := sections.middlePart.weighted (weight := mirror weight) contDiff_const positive
  obtain ⟨last, bend, lastPos, bendPos, finish⟩ := sections.rightPart.weighted (weight := weight) contDiff_const positive
  obtain ⟨center, centerPos, mid⟩ := corridor.slow_time shape control (sections.short shape) scale
    (continuousOn_const (c := (1 : ℝ)))
  refine ⟨left + last + center, bend, by positivity, bendPos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, sections.single_return shape control corridor scale, begin, finish, mid]
    with eps pos close one two three bias member small start entry bridge travel first endIn top orbit duration cycle hit
  obtain ⟨stop, ending, path, before, after, data, rfl⟩ := close bias member small start entry bridge travel first endIn top
    orbit duration cycle hit
  have lo := (abs_le.mp (one (-bias) (by rwa [abs_neg]) _ _ _ _ data.legs.first)).2
  have hi := (abs_le.mp (two bias small _ _ _ _ data.legs.last)).2
  have reg := (abs_le.mp (three bias small _ data.closed.segment)).2
  rw [reduced_middle shape control weight sections.positive sections.middlePart.inner.1] at lo
  rw [reduced_right shape control weight sections.positive sections.rightPart.inner.1] at hi
  rw [show mirror weight = weight by rfl] at lo
  simp only [weight, integrand, sub_zero, sub_self, zero_mul, one_mul, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero] at lo hi reg
  have cont := clock_continuous shape control
  have add (first middle last : ℝ) := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (cont.intervalIntegrable first middle) (cont.intervalIntegrable middle last)
  have width : 0 < eps := pos
  rw [outerTime, mul_add, mul_add, mul_add, integral_time _ _ _ _ _ width, integral_time _ _ _ _ _ width,
    Central.time_eq, ← mul_assoc, mul_inv_cancel₀ width.ne', one_mul,
    ← add (middle fast fold level) cut (right fast height), ← add (middle fast fold level) (-cut) cut]
  linarith only [lo, hi, reg]

end LongestPeriod.Branch
