module

public import Canard.Observation
public import Canard.RegularCosts

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace LongestPeriod

variable {fast slow weight path : ℝ → ℝ} {fold height lower upper cap low high eps bias : ℝ}
  {entry initial lo hi small large cut delay length start stop : ℝ}

theorem Central.Segment.observe (segment : Segment fast slow eps bias cap low high path)
    (shape : H1 fast fold height) (band : Band slow cap low high) (positive : 0 < eps) (regular : Continuous weight) :
    Observed (field fast slow eps bias) (trace fast eps cap path)
      (point fast eps cap (path cap)) (point fast eps (-cap) (path (-cap))) (time eps cap path)
      (scaled eps weight) (slowIntegral weight cap path) := by
  have nonzero (pos : ℝ) (mem : pos ∈ Icc (-cap) cap) : path pos ≠ 0 :=
    (band.positive.trans_le (segment.bounded mem).1).ne'
  have cont : ContinuousOn (fun pos => -(weight pos / path pos)) (Icc (-cap) cap) :=
    (regular.continuousOn.div₀ segment.continuous nonzero).neg
  have change : slowIntegral weight cap path = ∫ pos in cap..-cap, -(weight pos / path pos) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm, neg_neg, slowIntegral]
  rw [change]
  refine (segment.physical shape band positive).observe (coord := Prod.fst)
    (velocity := fun state => state.2 - fast state.1) rfl rfl cont
    (continuous_snd.sub (shape.smooth.continuous.comp continuous_fst)) (first_change _) ?_
  rintro _ ⟨pos, mem, rfl⟩
  refine ⟨mem, ?_⟩
  have good := nonzero pos mem
  simp only [point, scaled]
  field_simp
  ring

namespace Branch

theorem Arrival.price_continuous (arrival : Arrival fast slow eps bias entry initial lo hi cut delay length path stop)
    (box : Box fast slow lo hi small large) (tiny : |bias| ≤ small) (regular : Continuous weight) :
    ContinuousOn (fun clock => integrand slow weight bias (path clock)) (Icc 0 stop) := by
  have sub : Icc 0 stop ⊆ Icc 0 length := Icc_subset_Icc_right arrival.inside.2.le
  have cont := arrival.track.continuous.mono sub
  exact (regular.comp_continuousOn cont).div₀ ((box.regular.continuous.comp_continuousOn cont).sub continuousOn_const)
    (fun _ mem => (box.speed_pos tiny (arrival.track.bounded (sub mem))).ne')

theorem Arrival.datum_snd (fast : ℝ → ℝ) (entry cut stop : ℝ) (positive : 0 < eps) :
    entry - (Central.point fast eps cut (datum fast eps entry cut stop)).2 = stop := by
  simp only [Central.point, datum, mul_div_cancel₀ _ positive.ne']
  ring

theorem Arrival.observe (arrival : Arrival fast slow eps bias entry initial lo hi cut delay length path stop)
    (box : Box fast slow lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (long : 0 < delay) (regular : Continuous weight) :
    Observed (field fast slow eps bias) (arc entry stop path) (initial, entry)
      (Central.point fast eps cut (datum fast eps entry cut stop)) (time slow eps bias stop path)
      (scaled eps weight) (integral slow weight bias stop path) := by
  refine (arrival.physical box positive tiny long).observe (coord := fun state => entry - state.2)
    (velocity := fun state => -(eps * (bias - slow state.1))) (sub_self _) (datum_snd _ _ _ _ positive)
    (arrival.price_continuous box tiny regular)
    ((continuous_const.mul (continuous_const.sub (box.regular.continuous.comp continuous_fst))).neg)
    (fun full time diff => (second_change _ full time diff).const_sub entry) ?_
  rintro _ ⟨clock, mem, rfl⟩
  have good := box.speed_pos tiny (arrival.track.bounded (Icc_subset_Icc_right arrival.inside.2.le mem))
  simp only [integrand, scaled, sub_sub_cancel]
  exact ⟨mem, by rw [← mul_neg, neg_sub]; field_simp⟩

theorem Arrival.observe_backward
    (arrival : Arrival (mirror fast) (reverseSpeed slow) eps (-bias) entry initial lo hi cut delay length path stop)
    (box : Box (mirror fast) (reverseSpeed slow) lo hi small large) (control : H2 slow fold lower upper)
    (positive : 0 < eps) (tiny : |bias| ≤ small) (long : 0 < delay) (regular : Continuous weight) :
    Observed (field fast slow eps bias) (reflect '' arc entry stop path)
      (Central.point fast eps (-cut) (datum (mirror fast) eps entry cut stop)) (-initial, entry)
      (time (reverseSpeed slow) eps (-bias) stop path) (scaled eps weight)
      (integral (reverseSpeed slow) (mirror weight) (-bias) stop path) := by
  have rev : Continuous (mirror weight) := regular.comp continuous_neg
  have smallBias : |-bias| ≤ small := by rwa [abs_neg]
  have cont := (arrival.price_continuous box smallBias rev).neg
  have change : integral (reverseSpeed slow) (mirror weight) (-bias) stop path =
      ∫ clock in stop..0, -integrand (reverseSpeed slow) (mirror weight) (-bias) (path clock) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm, neg_neg, integral]
  rw [change]
  refine (arrival.backward box positive tiny long).observe (coord := fun state => entry - state.2)
    (velocity := fun state => -(eps * (bias - slow state.1))) (datum_snd (mirror fast) _ _ _ positive)
    (sub_self _) cont ((continuous_const.mul (continuous_const.sub
      (control.smooth.continuous.comp continuous_fst))).neg)
    (fun full time diff => (second_change _ full time diff).const_sub entry) ?_
  rintro _ ⟨_, ⟨clock, mem, rfl⟩, rfl⟩
  have good := box.speed_pos smallBias (arrival.track.bounded (Icc_subset_Icc_right arrival.inside.2.le mem))
  simp only [integrand, scaled, sub_sub_cancel, reflect, mirror, reverseSpeed, neg_sub_neg] at good ⊢
  exact ⟨mem, by field_simp⟩

end Branch

theorem Jump.Channel.Run.observe {channel : Channel fast slow height start stop}
    (run : channel.Run eps bias entry path) (shape : H1 fast fold height) (regular : Continuous weight) :
    Observed (field fast slow eps bias) (graphPiece path start stop) (start, entry) (stop, path stop)
      (time fast path start stop) (scaled eps weight) (eps * integral fast weight path start stop) := by
  have good (coord : ℝ) (mem : coord ∈ Icc start stop) : 0 < path coord - fast coord :=
    sub_pos.mpr ((channel.gap _ mem).trans_le (run.bounded mem).1)
  have cont : ContinuousOn (fun pos => eps * (weight pos / (path pos - fast pos))) (Icc start stop) :=
    continuousOn_const.mul (regular.continuousOn.div₀ (run.continuous.sub shape.smooth.continuous.continuousOn)
      (fun _ mem => (good _ mem).ne'))
  rw [integral, ← intervalIntegral.integral_const_mul]
  refine (run.physical shape).observe (coord := Prod.fst) (velocity := fun state => state.2 - fast state.1)
    rfl rfl cont (continuous_snd.sub (shape.smooth.continuous.comp continuous_fst)) (first_change _) ?_
  rintro _ ⟨pos, mem, rfl⟩
  exact ⟨mem, by simp only [scaled, mul_assoc, div_mul_cancel₀ _ (good pos mem).ne']⟩

end LongestPeriod
