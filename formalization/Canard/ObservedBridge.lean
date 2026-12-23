module

public import Canard.ObservedReturn

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage

def Sample.foldCost (sample : Sample) (slow : ℝ → ℝ) (start pos : ℝ) :=
  ∫ level in start..sample.leave pos, density slow sample.bias (sample.leftGraph level)

def Sample.foldTrace (sample : Sample) (start pos : ℝ) :=
  (fun level => (sample.leftGraph level, level)) '' Icc start (sample.leave pos)

variable {fast slow jump : ℝ → ℝ} {fold height lower upper start pos port : ℝ} {sample : Sample}
  {channel : Jump.Channel fast slow height pos port}
  (valid : Valid fast slow lower upper sample) (stroke : FoldStroke sample start pos)
include valid stroke

theorem Valid.stroke_density (control : H2 slow fold lower upper) :
    ContinuousOn (fun level => density slow sample.bias (sample.leftGraph level)) (Icc start (sample.leave pos)) := by
  have cont := valid.left_continuous.mono (show Icc start (sample.leave pos) ⊆ Icc sample.bottom sample.top from
    fun _ mem => Ioo_subset_Icc_self (valid.stroke_inside stroke mem))
  exact (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn cont)).inv₀
    (fun _ mem => (valid.left_speed control (valid.stroke_inside stroke mem)).ne')

theorem Valid.stroke_physical (control : H2 slow fold lower upper) :
    TraceSegment (field fast slow sample.eps sample.bias) (sample.foldTrace start pos)
      (sample.leftGraph start, start) (pos, sample.leave pos) (sample.foldCost slow start pos / sample.eps) := by
  have order := stroke.early.trans (valid.cut_levels stroke).1
  have width := valid.turns.positive
  rw [Sample.foldCost, ← intervalIntegral.integral_div]
  have segment := time_change (curve := fun level => (sample.leftGraph level, level))
    (rhs := field fast slow sample.eps sample.bias) order ((valid.stroke_density stroke control).div_const sample.eps)
    (fun _ mem => div_pos (inv_pos.mpr (valid.left_speed control (valid.stroke_inside stroke mem))) width)
  have eq : ∀ level ∈ Icc start (sample.leave pos), HasDerivAt (fun value => (sample.leftGraph value, value))
      ((density slow sample.bias (sample.leftGraph level) / sample.eps) •
        field fast slow sample.eps sample.bias (sample.leftGraph level, level)) level := by
    intro level mem
    have inside := valid.stroke_inside stroke mem
    have speed := valid.left_speed control inside
    apply ((valid.left_derivative control inside).prodMk (hasDerivAt_id' level)).congr_deriv
    ext <;> simp only [field, density, approachRate, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
  simpa only [valid.cut_last stroke, Sample.foldTrace] using segment eq

theorem Valid.bridge (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < start)
    (run : channel.Run sample.eps sample.bias (sample.leave pos) jump) :
    Branch.Bridge fast slow start port sample.eps sample.bias (sample.leftGraph start) (jump port)
      (sample.foldTrace start pos ∪ graphPiece jump pos port)
      (sample.foldCost slow start pos / sample.eps + Jump.time fast jump pos port) ∧
    ((sample.foldTrace start pos ∪ graphPiece jump pos port) ∩ sample.trace).Nonempty := by
  have segment := valid.stroke_physical stroke control
  have avoid : Central.avoidsLowerRay (sample.foldTrace start pos) := by
    rintro _ ⟨level, mem, rfl⟩ _
    exact positive.le.trans mem.1
  refine ⟨⟨segment.append (run.physical shape), avoid.union run.avoid⟩,
    (sample.leftGraph start, start), Or.inl segment.endpoints.1, sample.leftTime start, Prod.ext rfl ?_⟩
  exact (valid.low_left ⟨stroke.low.le, stroke.early⟩).2

end LongestPeriod.Competitor
