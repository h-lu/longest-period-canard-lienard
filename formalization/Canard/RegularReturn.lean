module

public import Canard.ObservedBridge

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage

def remainderTime (fast slow : ℝ → ℝ) (fold height start : ℝ) :=
  ∫ pos in middle fast fold start..right fast height, clockRate fast slow pos

variable {fast slow : ℝ → ℝ} {fold height lower upper start pos : ℝ} {along : Filter Sample}

theorem Cluster.rest_cost (limits : Cluster along fast slow fold height lower upper 0 fold (right fast height) height)
    (inside : start ∈ Ioo 0 height) (port : pos ∈ Ioo fold 0) (high : fast pos < start) :
    ∃ size bend : ℝ, 0 ≤ size ∧ 0 ≤ bend ∧ ∀ᶠ sample in along, ∃ change : ℝ,
      |change - (sample.leave pos - height)| ≤ size * sample.eps ∧
      sample.period ≤ sample.foldCost slow start pos + remainderTime fast slow fold height start +
        change * (1 / slow (right fast height)) + size * sample.eps + bend * change ^ 2 := by
  have shape := limits.shape
  have control := limits.control
  obtain ⟨endPos, first, last⟩ := exists_between shape.right_pos
  obtain ⟨channel⟩ := Jump.channel_exists shape control port ⟨first, last⟩
  obtain ⟨cut, ⟨sections⟩⟩ := Branch.sections_exist shape control inside ⟨first, last⟩
  obtain ⟨low, top, room, corridor⟩ := Central.corridor_exists shape control sections.positive (sections.short shape)
  obtain ⟨scale, posScale, captured⟩ := captures shape control
  obtain ⟨cost, bend, posCost, posBend, bound⟩ := sections.return_cost shape control corridor posScale
  obtain ⟨jump, posJump, jumps⟩ := channel.integral_bound shape (continuous_const (y := (1 : ℝ)))
  have price := channel.cost_pos
  refine ⟨cost + jump + channel.cost, bend, by positivity, posBend, ?_⟩
  have arrive := limits.entry_limit inside
  have leave := limits.leave_limit port
  have zero := limits.small.mono_right nhdsWithin_le_nhds
  have tiny : Tendsto (fun sample => sample.eps * channel.cost) along (𝓝 0) := by
    simpa using zero.mul_const channel.cost
  have near : Tendsto (fun sample => |sample.leave pos - height|) along (𝓝 0) := by
    simpa using (leave.sub_const height).abs
  have drift := limits.bias_limit.abs
  rw [control.zero, abs_zero] at drift
  have mid := sections.middlePart.inner
  have small := half_pos channel.positive
  have enough := (tiny.add near).eventually_lt_const
    (show (0 : ℝ) + 0 < sections.rightPart.radius by simpa using sections.rightPart.window.positive)
  filter_upwards [limits.valid, limits.strokes inside port high, captured limits, limits.small.eventually bound,
    arrive.neg.eventually (Ioo_mem_nhds mid.1 mid.2), drift.eventually_lt_const one_pos,
    tiny.eventually_lt_const small, near.eventually_lt_const small, enough]
    with sample valid stroke narrow estimate placed slowBias short close fits
  have width := valid.turns.positive
  obtain ⟨path, run⟩ := channel.run width slowBias.le short.le close.le
  have error := run.estimate width slowBias.le _ (right_mem_Icc.mpr channel.order.le)
  have time := (abs_le.mp (jumps _ _ _ _ run)).2
  rw [Jump.integral_time] at time
  obtain ⟨topArc, hit⟩ := valid.bridge stroke shape control inside.1 run
  have accepts : sections.middlePart.Accepts start (-sample.leftGraph start) :=
    ⟨by rw [sub_self, abs_zero]; exact sections.middlePart.window.positive.le, Ioo_subset_Ioc_self placed⟩
  have endIn : sections.rightPart.Accepts (path endPos) endPos :=
    ⟨(abs_sub_le _ (sample.leave pos) _).trans ((add_le_add_left error _).trans fits.le),
      sections.beyond.1, (sections.beyond.2.trans sections.rightPart.inner.2).le⟩
  have total := estimate _ valid.member narrow.le _ _ _ _ accepts endIn topArc _ _ valid.turns.cycle hit
  refine ⟨path endPos - height, ?_, ?_⟩
  · rw [sub_sub_sub_cancel_right]
    linarith only [error, mul_nonneg posCost width.le, mul_nonneg posJump width.le]
  rw [mul_add, mul_div_cancel₀ _ width.ne'] at total
  unfold Sample.period remainderTime
  linarith only [total, mul_le_mul_of_nonneg_left time width.le, mul_pos width price]

end LongestPeriod.Competitor
