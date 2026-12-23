module

public import Canard.BackwardBox
public import Canard.CentralBand

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Central

variable {fast slow actual approx remainder : ℝ → ℝ}
  {fold height lower upper start cap low high room scale eps bias target side error : ℝ}

theorem Graph.restrict (graph : Graph fast slow eps bias side 0 cap low high actual) (left : 0 ≤ start) :
    Graph fast slow eps bias side start cap low high actual :=
  ⟨fun _ mem => graph.bounded (Icc_subset_Icc_left left mem),
    fun _ mem => graph.equation _ (Icc_subset_Icc_left left mem)⟩

theorem Trial.restrict (trial : Trial fast slow eps target side 0 cap low high approx remainder) (left : 0 ≤ start) :
    Trial fast slow eps target side start cap low high approx remainder :=
  ⟨fun _ mem => trial.bounded (Icc_subset_Icc_left left mem), trial.continuous.mono (Icc_subset_Icc_left left),
    fun _ mem => trial.equation _ (Icc_subset_Icc_left left mem)⟩

theorem outward_regular (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : 0 < low) (eps bias side cap high : ℝ) :
    BoxRegular (outwardRate fast slow eps bias side) 0 cap low high := by
  have first := (contDiff_infty_iff_deriv.mp shape.smooth).2.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have second := control.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  unfold BoxRegular Function.uncurry outwardRate vector
  refine contDiffOn_const.mul (ContDiffOn.div_const (ContDiffOn.add (by fun_prop)
    (ContDiffOn.fun_div (by fun_prop) contDiffOn_snd ?_)) eps)
  exact fun _ mem => (pos.trans_le mem.2.1).ne'

theorem Corridor.principal_test (corridor : Corridor fast slow cap low high room)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (inside : fold < -cap) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ eps > 0,
      Approximation fast slow eps 0 cap low high (bound * eps) (principal fast slow) := by
  have smooth (pos : ℝ) (mem : pos ∈ Icc (-cap) cap) := principal_smooth shape control (inside.trans_le mem.1)
  have factor : ContinuousOn (fun pos => principal fast slow pos * deriv (principal fast slow) pos)
      (Icc (-cap) cap) := by
    intro pos mem
    have next := (smooth pos mem).derivWithin (m := ∞) (by simp)
    exact ((smooth pos mem).continuousAt.mul next.continuousAt).continuousWithinAt
  obtain ⟨bound, all⟩ := isCompact_Icc.exists_bound_of_continuousOn factor
  refine ⟨max bound 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro eps positive
  have eq (pos : ℝ) (mem : pos ∈ Icc (-cap) cap) :
      residual fast slow eps 0 (principal fast slow) pos =
        -eps * (principal fast slow pos * deriv (principal fast slow) pos) := by
    rw [residual, principal_identity shape control (inside.trans_le mem.1)]
    ring
  refine ⟨?_, fun pos mem => (smooth pos mem).differentiableAt (by simp),
    (continuousOn_const.mul factor).congr (fun pos mem => eq pos mem), ?_⟩
  · intro pos mem
    exact Ioo_subset_Icc_self (corridor.contains mem (by simpa using corridor.margin))
  · intro pos mem
    rw [eq pos mem, abs_mul, abs_neg, abs_of_pos positive, mul_comm]
    have estimate := all pos mem
    rw [Real.norm_eq_abs] at estimate
    exact mul_le_mul_of_nonneg_right (estimate.trans (le_max_left bound 1)) positive.le

def amplitude (cap low scale : ℝ) := Real.exp (lossRate low scale * cap)

def comparisonBound (eps cap low high scale error edge : ℝ) :=
  amplitude cap low scale * edge + massCeiling cap low high scale * √eps * (error / low)

theorem Graph.estimate (graph : Graph fast slow eps bias side start cap low high actual)
    (trial : Trial fast slow eps target side start cap low high approx remainder)
    (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (mem : start ∈ Icc 0 cap) (bound : ∀ time ∈ Icc start cap, |bias - target + remainder time| ≤ eps * error) :
    |actual start - approx start| ≤ comparisonBound eps cap low high scale error |actual cap - approx cap| := by
  apply (graph.gaussian trial band unit positive small mem.1 mem.2 le_rfl bound).trans
  have decay := div_pos band.drift_pos positive
  have expBound := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg decay.le
    (sub_nonneg.mpr (pow_le_pow_left₀ mem.1 mem.2 2))))
  have source := ((abs_nonneg _).trans (bound _ (left_mem_Icc.mpr mem.2)))
  have nonneg := nonneg_of_mul_nonneg_right source positive
  have short : eps / (start + √eps) ≤ √eps := by
    apply le_trans _ Real.div_sqrt.le
    exact div_le_div_of_nonneg_left positive.le (Real.sqrt_pos.mpr positive) (le_add_of_nonneg_left mem.1)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le expBound)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left short (band.ceiling_pos scale).le)
      (div_nonneg nonneg band.positive.le))

theorem Graph.track (graph : Graph fast slow eps bias side start cap low high actual)
    (test : Approximation fast slow eps target cap low high (error * eps) approx)
    (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (mem : start ∈ Icc 0 cap) {size : ℝ} (offset : |bias - target| ≤ size * eps) :
    |actual start - approx (side * start)| ≤
      comparisonBound eps cap low high scale (size + error) |actual cap - approx (side * cap)| := by
  refine graph.estimate ((test.trial unit band.positive positive).restrict mem.1) band unit positive small mem ?_
  intro time inside
  have bound := test.accuracy _ (wing_mem unit (Icc_subset_Icc_left mem.1 inside))
  rw [mul_comm eps, add_mul]
  exact (abs_add_le _ _).trans (add_le_add offset bound)

theorem Graph.difference (graph : Graph fast slow eps bias side 0 cap low high actual)
    (other : Graph fast slow eps target side 0 cap low high approx)
    (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (mem : start ∈ Icc 0 cap) : |actual start - approx start| ≤
      comparisonBound eps cap low high scale (|bias - target| / eps) |actual cap - approx cap| := by
  refine (graph.restrict mem.1).estimate (other.trial.restrict mem.1) band unit positive small mem ?_
  intro time _
  rw [mul_div_cancel₀ _ positive.ne', add_zero]

theorem Graph.unique (graph : Graph fast slow eps bias side 0 cap low high actual)
    (other : Graph fast slow eps bias side 0 cap low high approx)
    (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (terminal : actual cap = approx cap) : EqOn actual approx (Icc 0 cap) := by
  intro time mem
  simpa [comparisonBound, terminal, sub_eq_zero] using graph.difference other band unit positive small mem

end LongestPeriod.Central
