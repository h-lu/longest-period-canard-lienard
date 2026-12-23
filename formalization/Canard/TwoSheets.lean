module

public import Canard.CompetitorLimits

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper size low high time : ℝ} {sample : Sample}

def lowerError (fast : ℝ → ℝ) (height size high : ℝ) (sample : Sample) :=
  overshoot size high sample.eps + |fast sample.center| + |height - fast sample.minimum|

def upperError (fast : ℝ → ℝ) (height : ℝ) (sample : Sample) :=
  |sample.top - height| + |fast sample.minimum - height| + |fast sample.maximum - height|

namespace Valid
variable (valid : Valid fast slow lower upper sample)
include valid

theorem upper_error (here : time ∈ Icc sample.west sample.east) (height : ℝ) :
    |altitude sample.path time - height| ≤ upperError fast height sample := by
  have turns := valid.turns
  have high : altitude sample.path time ≤ sample.top := (turns.levels _).2
  have low : min (fast sample.minimum) (fast sample.maximum) ≤ altitude sample.path time := by
    rcases le_total time sample.peak with early | late
    · exact min_le_of_left_le (turns.west_level.symm.trans_le
        (turns.rises.monotoneOn (Ioo_subset_Icc_self turns.outward.inside)
          ⟨turns.outward.inside.1.le.trans here.1, early⟩ here.1))
    exact min_le_of_right_le (turns.east_level.symm.trans_le
      (turns.falls.antitoneOn ⟨late, here.2.trans turns.inward.inside.2.le⟩ (Ioo_subset_Icc_self turns.inward.inside) here.2))
  unfold upperError
  apply abs_sub_le_iff.mpr
  constructor
  · linarith [le_abs_self (sample.top - height), abs_nonneg (fast sample.minimum - height),
      abs_nonneg (fast sample.maximum - height)]
  rcases min_le_iff.mp low with le | le
  · linarith [abs_nonneg (sample.top - height), neg_le_abs (fast sample.minimum - height),
      abs_nonneg (fast sample.maximum - height)]
  linarith [abs_nonneg (sample.top - height), abs_nonneg (fast sample.minimum - height),
    neg_le_abs (fast sample.maximum - height)]

theorem lower_error (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (cage : Cage fast slow sample.eps sample.bias sample.center size low high sample.path)
    (estimates : Estimates fast fold height sample.center sample.peak sample.west sample.east
      (overshoot size high sample.eps) sample.path)
    (here : time ∈ Ico 0 sample.west ∪ Ioc sample.east sample.duration) :
    |altitude sample.path time - fast (abscissa sample.path time)| ≤ lowerError fast height size high sample := by
  have turns := valid.turns
  have negative : altitude sample.path time < fast (abscissa sample.path time) := by
    rcases here with early | late
    · exact sub_neg.mp (turns.outward.before _ early)
    exact sub_neg.mp (turns.final_leg late)
  rw [abs_of_neg (sub_neg.mpr negative), lowerError]
  have nonneg := abs_nonneg (fast sample.center)
  have extra := abs_nonneg (height - fast sample.minimum)
  have bottom := estimates.base.1.trans (turns.levels time).1
  have central (le : fast (abscissa sample.path time) ≤ fast sample.center) :
      -(altitude sample.path time - fast (abscissa sample.path time)) ≤
      overshoot size high sample.eps + |fast sample.center| + |height - fast sample.minimum| := by
    linarith [le_abs_self (fast sample.center)]
  rcases here with early | late
  · have mem := Ico_subset_Icc_self early
    rcases le_total (abscissa sample.path time) 0 with before | after
    · have bound := turns.head_floor cage shape mem before
      rcases min_le_iff.mp bound with one | two
      · change fast sample.minimum ≤ _ at one
        linarith [shape.before_origin before, le_abs_self (height - fast sample.minimum)]
      linarith
    have le := (turns.departing.antitoneOn (left_mem_Icc.mpr turns.outward.inside.1.le) mem early.1).trans_eq turns.base
    exact central (shape.right_mono.monotoneOn after (after.trans le) le)
  have mem := Ioc_subset_Icc_self late
  rcases le_total 0 (abscissa sample.path time) with after | before
  · linarith [turns.tail_floor cage shape mem after]
  have le := turns.finish.symm.trans_le (turns.returning.antitoneOn mem (right_mem_Icc.mpr turns.inward.inside.2.le) late.2)
  have start := (control.center_properties valid.member turns.root).1
  exact central (shape.mid_anti.antitoneOn ⟨start.le, le.trans before⟩ ⟨start.le.trans le, before⟩ le)

end Valid

def Approximates (along : Filter Sample) (sheet : ℝ → ℝ) (pieces : Sample → Set ℝ) :=
  ∃ error : Sample → ℝ, Tendsto error along (𝓝 0) ∧ ∀ᶠ sample in along,
    (∀ time ∈ pieces sample, |altitude sample.path time - sheet (abscissa sample.path time)| ≤ error sample) ∧
    (∀ pos ∈ Ioo sample.minimum sample.maximum, ∃ time ∈ pieces sample, abscissa sample.path time = pos)

namespace Cluster
variable {along : Filter Sample} [along.NeBot]
  (limits : Cluster along fast slow fold height lower upper 0 fold (right fast height) height)
include limits

omit [along.NeBot] in
theorem bottom_sheet : Approximates along fast
    (fun sample => Ico 0 sample.west ∪ Ioc sample.east sample.duration) := by
  obtain ⟨size, _, _, _, high, _, ready⟩ := limits.bounds
  refine ⟨fun sample => lowerError fast height size high sample, ?_, ?_⟩
  · have base := (limits.shape.smooth.continuous.tendsto _).comp limits.root
    have west := (limits.shape.smooth.continuous.tendsto _).comp limits.first
    simpa only [lowerError, Function.comp_apply, limits.shape.bottom, limits.shape.top, sub_self, abs_zero, add_zero]
      using (((overshoot_limit size high).comp limits.small).add base.abs).add (west.const_sub height).abs
  filter_upwards [limits.valid, ready] with sample valid data
  refine ⟨fun _ here => valid.lower_error limits.shape limits.control data.1 data.2 here, ?_⟩
  intro pos inside
  obtain ⟨time, here, eq, _⟩ := valid.turns.lower_pass inside
  exact ⟨time, here, eq⟩

theorem top_sheet : Approximates along (fun _ => height) (fun sample => Icc sample.west sample.east) := by
  refine ⟨fun sample => upperError fast height sample, ?_, ?_⟩
  · have west := (limits.shape.smooth.continuous.tendsto _).comp limits.first
    have east := (limits.shape.smooth.continuous.tendsto _).comp limits.last
    rw [limits.right_height] at east
    simpa only [upperError, Function.comp_apply, limits.shape.top, sub_self, abs_zero, add_zero] using
      (((limits.peak.sub_const height).abs).add (west.sub_const height).abs).add (east.sub_const height).abs
  filter_upwards [limits.valid] with sample valid
  refine ⟨fun _ here => valid.upper_error here height, ?_⟩
  intro pos inside
  obtain ⟨time, here, eq, _⟩ := valid.turns.upper_pass inside
  exact ⟨time, Ioo_subset_Icc_self here, eq⟩

end Cluster
end LongestPeriod.Competitor
