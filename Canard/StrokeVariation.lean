module

public import Canard.LocalPrices

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Competitor
open Passage

def Sample.motion (sample : Sample) (fast slow : ℝ → ℝ) :=
  approachRate fast slow sample.eps sample.bias sample.leftGraph

def Sample.turnLevel (sample : Sample) := altitude sample.path sample.west

variable {fast slow : ℝ → ℝ} {fold height lower upper start pos level cut stop : ℝ} {sample : Sample}
  (valid : Valid fast slow lower upper sample) (stroke : FoldStroke sample start pos)
include valid

theorem Valid.at_turn : sample.leftGraph sample.turnLevel = sample.minimum := by
  rw [Sample.leftGraph, Sample.turnLevel, valid.left_direct (Ioo_subset_Icc_self valid.turns.outward.inside)]
  rfl

theorem Valid.motion_sign (control : H2 slow fold lower upper) (mem : level ∈ Ioo sample.bottom sample.top) :
    (level ≤ sample.turnLevel → sample.motion fast slow level ≤ 0) ∧
    (sample.turnLevel ≤ level → 0 ≤ sample.motion fast slow level) := by
  have speed := mul_pos valid.turns.positive (valid.left_speed control mem)
  have zero : sample.motion fast slow sample.turnLevel = 0 := by
    rw [Sample.motion, approachRate, valid.at_turn, Sample.turnLevel, valid.turns.west_level]
    simp [Sample.minimum]
  constructor
  · intro before
    rcases before.lt_or_eq with early | rfl
    case inr => exact zero.le
    obtain ⟨here, eq⟩ := valid.low_left ⟨mem.1.le, early⟩
    apply div_nonpos_of_nonpos_of_nonneg _ speed.le
    have neg : altitude sample.path (sample.leftTime level) - fast (sample.leftGraph level) < 0 :=
      valid.turns.outward.before _ here
    rw [eq] at neg
    exact neg.le
  intro after
  rcases after.lt_or_eq with late | rfl
  case inr => exact zero.ge
  obtain ⟨here, eq⟩ := valid.high_left ⟨late, mem.2.le⟩
  apply div_nonneg _ speed.le
  have pos : 0 < altitude sample.path (sample.leftTime level) - fast (sample.leftGraph level) :=
    valid.turns.outward.after _ here
  rw [eq] at pos
  exact pos.le

include stroke

theorem Valid.motion_continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContinuousOn (sample.motion fast slow) (Icc start (sample.leave pos)) := by
  have cont := valid.left_continuous.mono (show Icc start (sample.leave pos) ⊆ Icc sample.bottom sample.top from
    fun _ mem => Ioo_subset_Icc_self (valid.stroke_inside stroke mem))
  exact (continuousOn_id.sub (shape.smooth.continuous.comp_continuousOn cont)).div
    (continuousOn_const.mul (continuousOn_const.sub (control.smooth.continuous.comp_continuousOn cont)))
    (fun _ mem => (mul_pos valid.turns.positive (valid.left_speed control (valid.stroke_inside stroke mem))).ne')

theorem Valid.stroke_variation (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    (∫ level in start..sample.leave pos, |sample.motion fast slow level|) =
      sample.leftGraph start + pos - 2 * sample.minimum := by
  have first : start ≤ sample.turnLevel := stroke.early.le
  have last : sample.turnLevel ≤ sample.leave pos := (valid.cut_levels stroke).1.le
  have reg := valid.motion_continuous stroke shape control
  have before : Icc start sample.turnLevel ⊆ Icc start (sample.leave pos) := Icc_subset_Icc le_rfl last
  have after : Icc sample.turnLevel (sample.leave pos) ⊆ Icc start (sample.leave pos) := Icc_subset_Icc first le_rfl
  have one := (reg.mono before).intervalIntegrable_of_Icc (μ := volume) first
  have two := (reg.mono after).intervalIntegrable_of_Icc (μ := volume) last
  have left : (∫ level in start..sample.turnLevel, |sample.motion fast slow level|) =
      ∫ level in start..sample.turnLevel, -sample.motion fast slow level := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le first]
    exact fun _ mem => abs_of_nonpos ((valid.motion_sign control (valid.stroke_inside stroke (before mem))).1 mem.2)
  have right : (∫ level in sample.turnLevel..sample.leave pos, |sample.motion fast slow level|) =
      ∫ level in sample.turnLevel..sample.leave pos, sample.motion fast slow level := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le last]
    exact fun _ mem => abs_of_nonneg ((valid.motion_sign control (valid.stroke_inside stroke (after mem))).2 mem.1)
  have diff (level : ℝ) (mem : level ∈ Icc start (sample.leave pos)) :
      HasDerivAt sample.leftGraph (sample.motion fast slow level) level :=
    valid.left_derivative control (valid.stroke_inside stroke mem)
  rw [← intervalIntegral.integral_add_adjacent_intervals one.abs two.abs, left, right,
    intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ mem => diff _ (before ((uIcc_of_le first).subset mem))) one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ mem => diff _ (after ((uIcc_of_le last).subset mem))) two,
    valid.at_turn, valid.cut_last stroke]
  ring

theorem Valid.partial_variation (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (mem : stop ∈ Icc start (sample.leave pos)) (small : pos - 2 * cut ≤ sample.minimum) :
    (∫ level in start..stop, |sample.motion fast slow level|) ≤ 4 * cut := by
  have reg := (valid.motion_continuous stroke shape control).abs
  apply le_trans (intervalIntegral.integral_mono_interval le_rfl mem.1 mem.2
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => abs_nonneg _)
    (reg.intervalIntegrable_of_Icc (mem.1.trans mem.2)))
  rw [valid.stroke_variation stroke shape control]
  linarith [stroke.first]

end LongestPeriod.Competitor
