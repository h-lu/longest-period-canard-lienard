module

public import Canard.RegularSections

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Central

variable {fast slow : ℝ → ℝ} {fold height lower upper start stop eps side cap low high scale : ℝ}
  {base : Plane} {paths : Plane → ℝ → ℝ} {bias : Plane → ℝ}

theorem Graph.regular_end (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : 0 < eps) (bottom : 0 < low) (order : start ≤ stop)
    (runs : ∀ᶠ data in 𝓝 base, Graph fast slow eps (bias data) side start stop low high (paths data) ∧
      ContDiffAt ℝ ∞ bias data ∧ ContDiffAt ℝ ∞ (fun input => paths input stop) data) :
    ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ (fun input => paths input start) data ∧
      ContDiffAt ℝ ∞ (fun input => ∫ time in stop..start, (eps * paths input time)⁻¹) data := by
  let zone := {point : ScalarRead.Variable | 0 < point.2.2}
  let rate := fun point : ScalarRead.Variable => outwardRate fast slow eps point.1.1 side point.2.1 point.2.2
  let price := fun point : ScalarRead.Variable => (eps * point.2.2)⁻¹
  have := (contDiff_infty_iff_deriv.mp shape.smooth).2
  have := control.smooth
  have opened : IsOpen zone := isOpen_lt continuous_const continuous_snd.snd
  have reg : ContDiffOn ℝ ∞ rate zone := by
    intro point mem
    have good : 0 < point.2.2 := mem
    unfold rate outwardRate vector
    exact (show ContDiffAt ℝ ∞ _ point by fun_prop (disch := positivity)).contDiffWithinAt
  have cost : ContDiffOn ℝ ∞ price zone := by
    intro point mem
    have good : 0 < point.2.2 := mem
    unfold price
    exact (show ContDiffAt ℝ ∞ _ point by fun_prop (disch := positivity)).contDiffWithinAt
  have useData := ScalarRead.readings (base := base) (paths := paths) (params := fun input => (bias input, 0))
    opened reg cost (right_mem_Icc.mpr order)
  obtain ⟨_, smooth⟩ := useData (by
    filter_upwards [runs] with data run
    exact ⟨run.2.1.prodMk contDiffAt_const, run.2.2, fun _ mem =>
      ⟨bottom.trans_le (run.1.bounded mem).1, run.1.equation _ mem⟩⟩)
  exact smooth.fixed (left_mem_Icc.mpr order)

theorem Segment.regular_time (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (band : Band slow cap low high) (pos : 0 < eps)
    (runs : ∀ᶠ data in 𝓝 base, Segment fast slow eps (bias data) cap low high (paths data) ∧
      ContDiffAt ℝ ∞ bias data ∧ ContDiffAt ℝ ∞ (fun input => paths input cap) data) :
    ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ (fun input => time eps cap (paths input)) data := by
  have computed := Graph.regular_end (base := base) (side := 1) (bias := bias) (paths := paths) (high := high)
    shape control pos band.positive (neg_le_self band.length.le) (by
      filter_upwards [runs] with data run
      exact ⟨⟨run.1.bounded, fun point mem => by simpa [outwardRate] using run.1.equation _ mem⟩, run.2⟩)
  filter_upwards [computed] with data good
  apply good.2.neg.congr_of_eventuallyEq
  exact Eventually.of_forall fun input => intervalIntegral.integral_symm _ _

theorem Pair.gap_bound {left right otherLeft otherRight : ℝ → ℝ} {first last edge : ℝ}
    (pair : Pair fast slow eps first cap low high left right)
    (other : Pair fast slow eps last cap low high otherLeft otherRight)
    (band : Band slow cap low high) (pos : 0 < eps) (small : |first| ≤ scale * eps) (long : √eps ≤ cap)
    (one : |left cap - otherLeft cap| ≤ edge) (two : |right cap - otherRight cap| ≤ edge) :
    2 * weight eps cap low high scale * (|first - last| - cost eps cap low high scale * edge) ≤
      eps * |(left 0 - right 0) - (otherLeft 0 - otherRight 0)| := by
  obtain ⟨sign, unit, dir⟩ := choose_sign (first - last)
  have estimate {side : ℝ} {actual approx : ℝ → ℝ} (direction : |side| = 1)
      (graph : Graph fast slow eps first side 0 cap low high actual)
      (second : Graph fast slow eps last side 0 cap low high approx) (bound : |actual cap - approx cap| ≤ edge) :
      sign * signedGap eps side actual approx 0 ≤
        weight eps cap low high scale * (cost eps cap low high scale * edge - |first - last|) := by
    have basic := graph.origin second.trial band direction pos small long (error := 0) (fun _ _ => (abs_zero).le)
      unit (dir.symm ▸ abs_nonneg (first - last))
    rw [dir, sub_zero] at basic
    rw [mul_sub, ← mul_assoc, cost, mul_div_cancel₀ _ (band.weight_pos pos scale).ne', weight, div_mul_eq_mul_div,
      mul_div_assoc (massFloor _ _ _ _ * _)]
    exact basic.trans (sub_le_sub (mul_le_mul_of_nonneg_left bound (mul_nonneg
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le pos.le)) le_rfl)
  have minus := estimate (by norm_num) pair.minus other.minus one
  have plus := estimate abs_one pair.plus other.plus two
  have compare (value : ℝ) : sign * value ≤ |value| := (le_abs_self (sign * value)).trans_eq
    (by rw [abs_mul, unit, one_mul])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (compare _) pos.le)
  unfold signedGap at minus plus
  linarith only [minus, plus]

end LongestPeriod.Central
