module

public import Canard.Continuation
public import Canard.EscapeCycles
public import Canard.FourthOrder

@[expose] public section
noncomputable section
open Filter Set Topology Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {eps bases biases periods minima : Index → ℝ} {traces : Index → Set Plane}

theorem CrossingFamily.multiplier_limit
    (family : CrossingFamily along fast slow fold height lower upper eps bases biases periods minima traces)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    Tendsto (fun idx => -(eps idx) * Real.log (multiplier fast slow (eps idx) (biases idx) (traces idx)
      (periods idx))) along (𝓝 (weightedTime fast slow (deriv fast) fold height)) := by
  have smooth := (contDiff_infty_iff_deriv.mp shape.smooth).2
  apply (family.weighted _ (smooth.of_le (by simp))).congr'
  filter_upwards [family.actual] with idx actual
  rw [actual.2.1.floquet shape control, Real.log_exp, neg_mul_neg]

theorem CrossingFamily.attracting
    (family : CrossingFamily along fast slow fold height lower upper eps bases biases periods minima traces)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : ∀ᶠ idx in along, 0 < eps idx) (sign : 0 < weightedTime fast slow (deriv fast) fold height) :
    ∀ᶠ idx in along, Attracting fast slow (eps idx) (biases idx) (traces idx) (periods idx) := by
  have smooth := (contDiff_infty_iff_deriv.mp shape.smooth).2
  have toward := family.weighted _ (smooth.of_le (by simp))
  filter_upwards [family.actual, pos, toward.eventually_const_lt sign] with idx actual positive good
  exact (actual.2.1.attracting_iff shape control).mpr (pos_of_mul_pos_right good positive.le)

theorem CrossingFamily.repelling
    (family : CrossingFamily along fast slow fold height lower upper eps bases biases periods minima traces)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : ∀ᶠ idx in along, 0 < eps idx) (sign : weightedTime fast slow (deriv fast) fold height < 0) :
    ∀ᶠ idx in along, Repelling fast slow (eps idx) (biases idx) (traces idx) (periods idx) := by
  have smooth := (contDiff_infty_iff_deriv.mp shape.smooth).2
  have toward := family.weighted _ (smooth.of_le (by simp))
  filter_upwards [family.actual, pos, toward.eventually_lt_const sign] with idx actual positive good
  apply (actual.2.1.repelling_iff shape control).mpr
  exact lt_of_not_ge fun nonneg => good.not_ge (mul_nonneg positive.le nonneg)

theorem CrossingFamily.example_repelling {param : ℝ}
    (family : CrossingFamily along cubic (Example.restoring param) (-1) (1/6) lower upper eps bases biases periods
      minima traces) (valid : param ∈ Icc 3 4) (control : H2 (Example.restoring param) (-1) lower upper)
    (positive : ∀ᶠ idx in along, 0 < eps idx) :
    ∀ᶠ idx in along, Repelling cubic (Example.restoring param) (eps idx) (biases idx) (traces idx) (periods idx) :=
  family.repelling cubic_shape control positive (Example.weight_negative valid control)

theorem example_repellers {param : ℝ} (valid : param ∈ Icc 3 4)
    (positive : ∀ᶠ idx in along, 0 < eps idx) (recedes : Tendsto bases along atTop)
    (shallow : Tendsto (fun idx => cubeRoot (eps idx) ^ 2 * bases idx) along (𝓝 0)) :
    ∃ lower upper, LocalData cubic (Example.restoring param) (-1) (1/6) lower upper 4 1 ∧
      Gaps cubic (Example.restoring param) (-1) (1/6) lower ∧ ∃ biases periods minima traces,
      CrossingFamily along cubic (Example.restoring param) (-1) (1/6) lower upper eps bases biases periods minima traces ∧
      ∀ᶠ idx in along, Repelling cubic (Example.restoring param) (eps idx) (biases idx) (traces idx) (periods idx) := by
  obtain ⟨_, _, left, right, data, gaps, negative⟩ := Example.inputs valid
  obtain ⟨_, _, _, _, family, _⟩ := escape_cycles data.shape data.bias data.units positive recedes shallow
  exact ⟨left, right, data, gaps, _, _, _, _, family, family.repelling data.shape data.bias positive negative⟩

theorem vdp_attractors (positive : ∀ᶠ idx in along, 0 < eps idx) (recedes : Tendsto bases along atTop)
    (shallow : Tendsto (fun idx => cubeRoot (eps idx) ^ 2 * bases idx) along (𝓝 0)) :
    ∃ biases periods minima traces, CrossingFamily along cubic id (-1) (1/6) (-1/2) (1/2) eps bases
      biases periods minima traces ∧ Tendsto (fun idx => eps idx * periods idx) along (𝓝 (9/8)) ∧
      (fun idx => biases idx - (-eps idx - 12 * eps idx ^ 2)) =O[along] (fun idx => eps idx ^ 3) ∧
      Tendsto (fun idx => -(eps idx) * Real.log (multiplier cubic id (eps idx) (biases idx) (traces idx)
        (periods idx))) along (𝓝 (9/64)) ∧ ∀ᶠ idx in along, biases idx < 0 ∧
        Hyperbolic cubic id (eps idx) (biases idx) (traces idx) (periods idx) ∧
        Attracting cubic id (eps idx) (biases idx) (traces idx) (periods idx) := by
  obtain ⟨biases, periods, minima, traces, family, leading, negative, series⟩ :=
    vdp_escape_cycles positive recedes shallow
  refine ⟨biases, periods, minima, traces, family, leading, series, ?_, ?_⟩
  · simpa only [vdp_weightedTime] using family.multiplier_limit cubic_shape vdp_bias
  · filter_upwards [negative, family.attracting cubic_shape vdp_bias positive
      (by rw [vdp_weightedTime]; norm_num)] with idx neg stable
    exact ⟨neg, stable.hyperbolic, stable⟩

end LongestPeriod.Passage
