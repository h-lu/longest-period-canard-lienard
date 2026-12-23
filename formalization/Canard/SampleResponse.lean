module

public import Canard.StripCompare

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Passage

def slopeGradient (fast slow : ℝ → ℝ) (point : Sample) := deriv (graphSlope fast slow point.1) point.2

def logDrift (slow : ℝ → ℝ) (point : Sample) := Real.log (point.1.1 - slow point.2)

def priceAt (slow : ℝ → ℝ) (point : Sample) := density slow point.1.1 point.2

def SmoothSample (slow : ℝ → ℝ) (func : Sample → ℝ) : Prop :=
  ∀ point : Sample, 0 < point.1.1 - slow point.2 → ContDiffAt ℝ ∞ func point

def sampleCost (func : Sample → ℝ) (fold height delta bias : ℝ) (path : ℝ → ℝ) (start stop : ℝ) :=
  delta ^ 2 * ∫ level in start..stop, func (sample fold height delta bias path level)

structure SampleControl (slow : ℝ → ℝ) (fold height eta : ℝ) (func : Sample → ℝ) (size : ℝ) : Prop where
  nonneg : 0 ≤ size
  continuous : ContinuousOn func (solid slow fold height eta)
  shift : ∀ first ∈ solid slow fold height eta, ∀ last ∈ solid slow fold height eta, ∀ distance : ℝ,
    dist first last ≤ (1 + 4 * (-fold)) * distance → |func first - func last| ≤ size * distance

variable {fast slow path other : ℝ → ℝ} {fold height lower upper eta delta bias target base cap level start stop size : ℝ}
  {func : Sample → ℝ}

theorem gradient_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    SmoothSample slow (slopeGradient fast slow) :=
  fun _ good => partial_smooth (func := graphSlope fast slow) (slope_smooth shape control good)

theorem logDrift_smooth (control : H2 slow fold lower upper) : SmoothSample slow (logDrift slow) := by
  intro point good
  have reg := control.smooth
  exact (show ContDiffAt ℝ ∞ (fun input : Sample => input.1.1 - slow input.2) point by fun_prop).log good.ne'

theorem priceAt_smooth (control : H2 slow fold lower upper) : SmoothSample slow (priceAt slow) :=
  fun _ good => price_smooth control good

theorem SmoothSample.control (regular : SmoothSample slow func) (shape : H1 fast fold height)
    (drift : H2 slow fold lower upper) (eta : ℝ) : ∃ size, SampleControl slow fold height eta func size := by
  have safe (point : Sample) (mem : point ∈ solid slow fold height eta) : 0 < point.1.1 - slow point.2 :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) mem.2
  have lips : LocallyLipschitzOn (solid slow fold height eta) func := by
    intro point mem
    obtain ⟨bound, window, around, lip⟩ := ((regular point (safe _ mem)).of_le
      (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).exists_lipschitzOnWith
    exact ⟨bound, window, mem_nhdsWithin_of_mem_nhds around, lip⟩
  obtain ⟨bound, lip⟩ := lips.exists_lipschitzOnWith_of_compact (solid_compact drift height eta)
  have neg := neg_pos.mpr shape.negative
  refine ⟨(bound : ℝ) * (1 + 4 * (-fold)), mul_nonneg bound.coe_nonneg (by positivity),
    fun _ mem => (regular _ (safe _ mem)).continuousAt.continuousWithinAt, ?_⟩
  intro first left last right distance boundDist
  rw [← Real.dist_eq, mul_assoc]
  exact (lip.dist_le_mul _ left _ right).trans (mul_le_mul_of_nonneg_left boundDist bound.coe_nonneg)

namespace SampleControl
variable (test : SampleControl slow fold height eta func size)
    (strip : StripData fast slow fold eta delta bias cap) (arc : Crossing fast slow fold delta bias cap base path)
    (second : StripData fast slow fold eta delta target cap) (next : Crossing fast slow fold delta target cap base other)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include test strip arc

theorem regular : ContinuousOn (fun level => func (sample fold height delta bias path level)) (Icc (-cap) 0) :=
  test.continuous.comp (sample_continuous _ _ _ _ (HasDerivAt.continuousOn arc.equation))
    (fun _ mem => strip.sample_mem arc _ mem)

include second next shape control

theorem point_change (mem : level ∈ Icc (-cap) 0) :
    |func (sample fold height delta bias path level) - func (sample fold height delta target other level)| ≤
      size * |bias - target| :=
  test.shift _ (strip.sample_mem arc _ mem) _ (second.sample_mem next _ mem) _
    (strip.sample_change arc second next shape control mem)

theorem integral_change (left : start ∈ Icc (-cap) 0) (right : stop ∈ Icc (-cap) 0) :
    |sampleCost func fold height delta bias path start stop - sampleCost func fold height delta target other start stop| ≤
      eta * size * |bias - target| := by
  have sub := uIcc_subset_Icc left right
  have length : |stop - start| ≤ cap := abs_le.mpr
    ⟨by linarith [right.1, left.2], by linarith [right.2, left.1]⟩
  rw [sampleCost, sampleCost, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs,
    ← intervalIntegral.integral_sub ((test.regular strip arc).mono sub).intervalIntegrable
      ((test.regular second next).mono sub).intervalIntegrable]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := start) (b := stop)
    (f := fun level => func (sample fold height delta bias path level) - func (sample fold height delta target other level))
    (C := size * |bias - target|) (fun _ mem => (Real.norm_eq_abs _).trans_le
      (test.point_change strip arc second next shape control (sub (uIoc_subset_uIcc mem))))
  have small := bound.trans (mul_le_mul_of_nonneg_left length (mul_nonneg test.nonneg (abs_nonneg _)))
  apply (mul_le_mul_of_nonneg_left small (sq_nonneg delta)).trans_eq
  rw [← strip.depth]
  ring

end SampleControl
end LongestPeriod.Passage
