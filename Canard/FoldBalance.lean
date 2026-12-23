module

public import Canard.FoldPrice

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow curve : ℝ → ℝ}
  {fold height lower upper eta start eps bias cut level scale : ℝ} {deltas biases caps bases : Index → ℝ}
  {paths : Index → ℝ → ℝ}

namespace Approach

variable (arc : Approach fast slow fold height start eps bias cut curve)
include arc

theorem gap_control (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (mem : level ∈ Icc start cut) :
    fast (curve level) - level ≤ -(2 * eps) * approachRate fast slow eps bias curve level := by
  have inside : level ∈ Icc start height := ⟨mem.1, mem.2.trans arc.atCut.2⟩
  have nonneg := sub_nonneg.mpr (arc.gap_nonneg shape control mem)
  have small : bias - slow (curve level) ≤ 2 := (arc.drift _ inside).2.trans (by norm_num)
  rw [approachRate, ← mul_div_assoc, le_div_iff₀ (arc.denom inside)]
  linarith only [mul_le_mul_of_nonneg_left small (mul_nonneg nonneg arc.positive.le)]

theorem end_order (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (mem : level ∈ Icc cut height) :
    reference fast slow (deriv fast) fold level ≤ weighted slow (deriv fast) bias (curve level) := by
  have active : level ∈ Icc start height := ⟨arc.atCut.1.trans mem.1, mem.2⟩
  have valid : level ∈ Ioc 0 height := ⟨arc.inside.1.trans_le active.1, mem.2⟩
  have middleSign : deriv fast (middle fast fold level) ≤ 0 := by
    rcases (shape.middle_spec (Ioc_subset_Icc_self valid)).1.1.eq_or_lt with eq | lt
    · rw [← eq, (shape.stationary _).mpr (Or.inl rfl)]
    · exact (shape.mid_sign ⟨lt, middle_negative shape valid⟩).le
  have outerSign : 0 ≤ deriv fast (curve level) := by
    rcases (arc.last level mem).eq_or_lt with eq | lt
    · rw [eq, (shape.stationary _).mpr (Or.inl rfl)]
    · exact (shape.left_sign lt).le
  exact (mul_nonpos_of_nonpos_of_nonneg middleSign (inv_nonneg.mpr (middle_drift shape control valid).le)).trans
    (mul_nonneg outerSign (inv_nonneg.mpr ((show (0 : ℝ) ≤ 1/2 by norm_num).trans (arc.drift _ active).1)))

theorem price_continuous (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContinuousOn (fun point => weighted slow (deriv fast) bias (curve point)) (Icc start height) := by
  have cont := HasDerivAt.continuousOn arc.equation
  exact ((contDiff_infty_iff_deriv.mp shape.smooth).2.continuous.comp_continuousOn cont).mul
    ((continuousOn_const.sub (control.smooth.continuous.comp_continuousOn cont)).inv₀
      (fun _ mem => ((show (0 : ℝ) < 1/2 by norm_num).trans_le (arc.drift _ mem).1).ne'))

theorem first_control (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {coeff size : ℝ} (nonneg : 0 ≤ coeff)
    (bound : ∀ first ∈ Icc fold (middle fast fold start), ∀ second ∈ Icc first (middle fast fold start),
      ∀ parameter : ℝ, 1/2 ≤ parameter - slow first → weighted slow (deriv fast) 0 second ≤
        weighted slow (deriv fast) parameter first + size * |parameter| + coeff * (fast first - fast second))
    (mem : level ∈ Icc start cut) :
    reference fast slow (deriv fast) fold level ≤ weighted slow (deriv fast) bias (curve level) + size * |bias| -
      2 * coeff * eps * approachRate fast slow eps bias curve level := by
  have inside : level ∈ Icc start height := ⟨mem.1, mem.2.trans arc.atCut.2⟩
  obtain ⟨here, inv⟩ := shape.middle_spec ⟨arc.inside.1.le.trans mem.1, inside.2⟩
  obtain ⟨there, eq⟩ := shape.middle_spec (Ioo_subset_Icc_self arc.inside)
  have close := arc.ordered shape control mem
  have small := (shape.mid_anti.le_iff_ge there here).mp (eq.trans_le (mem.1.trans_eq inv.symm))
  have est := bound _ ⟨arc.first _ mem, close.trans small⟩ _ ⟨close, small⟩ _ (arc.drift _ inside).1
  rw [inv] at est
  unfold reference
  linarith only [est, mul_le_mul_of_nonneg_left (arc.gap_control shape control mem) nonneg]

end Approach

theorem approach_balance (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (initial : start ∈ Ioo 0 height) (scale : ℝ) :
    ∃ error : ℝ, ∀ eps bias cut curve, Approach fast slow fold height start eps bias cut curve →
      |bias| ≤ scale * eps → (∫ point in start..height, reference fast slow (deriv fast) fold point) ≤
        (∫ point in start..height, weighted slow (deriv fast) bias (curve point)) + error * eps := by
  obtain ⟨coeff, nonneg, size, good, bound⟩ := price_estimate shape control (shape.interior initial).2.1.2
  refine ⟨(height - start) * size * scale + 2 * coeff * (middle fast fold start - fold), ?_⟩
  intro eps bias cut curve arc tiny
  have cont := arc.price_continuous shape control
  have comp := (reference_continuous shape control (contDiff_infty_iff_deriv.mp shape.smooth).2.continuous).mono
    (Icc_subset_Ioc_left initial.1)
  have first : Icc start cut ⊆ Icc start height := Icc_subset_Icc_right arc.atCut.2
  have last : Icc cut height ⊆ Icc start height := Icc_subset_Icc_left arc.atCut.1
  have beginRef := (comp.mono first).intervalIntegrable_of_Icc (μ := volume) arc.atCut.1
  have endRef := (comp.mono last).intervalIntegrable_of_Icc (μ := volume) arc.atCut.2
  have beginPath := (cont.mono first).intervalIntegrable_of_Icc (μ := volume) arc.atCut.1
  have endPath := (cont.mono last).intervalIntegrable_of_Icc (μ := volume) arc.atCut.2
  have rate := ((arc.rate_continuous shape control).mono first).intervalIntegrable_of_Icc (μ := volume) arc.atCut.1
  have shift : IntervalIntegrable (fun _ => size * |bias|) volume start cut := intervalIntegrable_const
  have early := intervalIntegral.integral_mono_on arc.atCut.1 beginRef
    ((beginPath.add shift).sub (rate.const_mul (2 * coeff * eps))) (fun _ => arc.first_control shape control nonneg bound)
  have late := intervalIntegral.integral_mono_on arc.atCut.2 endRef endPath (fun _ => arc.end_order shape control)
  have diff := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun point mem => arc.equation point (first (by simpa only [uIcc_of_le arc.atCut.1] using mem))) rate
  rw [intervalIntegral.integral_sub (beginPath.add shift) (rate.const_mul _), intervalIntegral.integral_add beginPath shift,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, diff, arc.crosses] at early
  rw [← intervalIntegral.integral_add_adjacent_intervals beginRef endRef,
    ← intervalIntegral.integral_add_adjacent_intervals beginPath endPath]
  have small := mul_le_mul (sub_le_sub_right arc.atCut.2 start) (mul_le_mul_of_nonneg_left tiny good)
    (mul_nonneg good (abs_nonneg _)) (sub_nonneg.mpr initial.2.le)
  have short := mul_le_mul_of_nonneg_left (arc.ordered shape control (left_mem_Icc.mpr arc.atCut.1))
    (show 0 ≤ 2 * coeff * eps from mul_nonneg (by positivity) arc.positive.le)
  linarith only [early, late, small, short]

theorem Entrance.balance (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (tiny : ∀ᶠ idx in along, |biases idx| ≤ scale * deltas idx ^ 3) :
    ∃ error : ℝ, ∀ᶠ idx in along,
      (∫ pos in fold..middle fast fold (height - eta), deriv fast pos * clockRate fast slow pos) ≤
      cost slow (deriv fast) fold (deltas idx) (biases idx) (paths idx) (-caps idx) 0 + error * deltas idx ^ 3 := by
  have inside : height - eta ∈ Ioo 0 height := ⟨sub_pos.mpr entrance.inside.2, sub_lt_self _ entrance.inside.1⟩
  obtain ⟨error, works⟩ := approach_balance shape control inside scale
  refine ⟨error, ?_⟩
  filter_upwards [entrance.approach shape, tiny, entrance.depth, entrance.escape.positive] with idx arc small depth pos
  rw [← reference_integral shape control (contDiff_infty_iff_deriv.mp shape.smooth).2.continuous inside,
    ← pull_eq _ _ _ _ _ _ pos depth]
  exact works _ _ _ _ arc small

end LongestPeriod.Passage
