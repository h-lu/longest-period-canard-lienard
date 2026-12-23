module

public import Canard.RegularUpper

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod.Competitor
open Passage

structure LocalPrices (fast slow : ℝ → ℝ) (fold height radius size : ℝ) : Prop where
  wide : 0 < radius
  positive : 0 < size
  drift : ∀ bias, |bias| ≤ radius → ∀ pos, |pos - fold| ≤ radius → bias - slow pos ≤ 2
  price : ∀ bias, |bias| ≤ radius → ∀ pos, |pos - fold| ≤ radius → ∀ root, |root - fold| ≤ radius →
    |density slow bias pos - density slow 0 root| ≤ size * (|bias| + |pos - root|)
  fall : AntitoneOn (fun pos => fast pos + (pos - fold) ^ 2 / 4) (Icc fold (fold + radius))
  drop : ∀ pos ∈ Icc fold (fold + radius), height - fast pos ≤ (pos - fold) ^ 2

variable {fast slow : ℝ → ℝ} {fold height lower upper radius size delta pos root : ℝ}

theorem local_prices (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) : ∃ radius size, LocalPrices fast slow fold height radius size := by
  have smooth : ContDiffAt ℝ 1 (fun pair : Plane => density slow pair.1 pair.2) (0, fold) := by
    have regular := control.smooth.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    exact (contDiffAt_fst.sub (regular.contDiffAt.comp _ contDiffAt_snd)).inv (by simp [units.2])
  obtain ⟨bound, region, around, lip⟩ := smooth.exists_lipschitzOnWith
  obtain ⟨width, wide, near⟩ := Metric.mem_nhds_iff.mp around
  obtain ⟨room, large, tube⟩ := fold_neighborhood shape control units
  have curv := (bend_continuous shape).tendsto fold
  rw [show bend fast fold fold = 1 by rw [bend, dslope_same, units.1]] at curv
  obtain ⟨span, good, convex⟩ := Metric.eventually_nhds_iff.mp (curv.eventually_const_lt (by norm_num : (1/2 : ℝ) < 1))
  obtain ⟨radius, pos, small⟩ := exists_between (lt_min wide (lt_min large (lt_min good (by norm_num : (0 : ℝ) < 1/4))))
  obtain ⟨one, rest⟩ := lt_min_iff.mp small
  obtain ⟨two, rest⟩ := lt_min_iff.mp rest
  obtain ⟨three, four⟩ := lt_min_iff.mp rest
  have inside (point : ℝ) (mem : point ∈ Icc fold (fold + radius)) : |point - fold| ≤ radius :=
    by rw [abs_of_nonneg (sub_nonneg.mpr mem.1)]; linarith [mem.2]
  have placed (bias point : ℝ) (narrow : |bias| ≤ radius) (fits : |point - fold| ≤ radius) : (bias, point) ∈ region := by
    apply near
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact (max_le narrow fits).trans_lt one
  refine ⟨radius, (bound : ℝ) + 1, pos, by positivity, ?_, ?_, ?_, ?_⟩
  · intro bias narrow point fits
    have bound := (tube _ (fits.trans_lt two)).2.2
    rw [add_sub_cancel] at bound
    linarith [le_abs_self bias]
  · intro bias narrow point fits root close
    have boundPair := lip.dist_le_mul _ (placed _ _ narrow fits) _ (placed 0 _ (by simpa using pos.le) close)
    rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at boundPair
    exact boundPair.trans (mul_le_mul (by linarith) (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))) (le_max_of_le_left (abs_nonneg _)) (by positivity))
  · apply StrictAntiOn.antitoneOn
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (shape.smooth.continuous.continuousOn.add (by fun_prop))
    rw [interior_Icc]
    intro point mem
    have rate := ((shape.diff point).hasDerivAt.add ((((hasDerivAt_id' point).sub_const fold).pow 2).div_const 4))
    erw [rate.deriv]
    have lower := convex (show dist point fold < span by
      rw [Real.dist_eq]; exact (inside _ (Ioo_subset_Icc_self mem)).trans_lt three)
    have eq := chord_mul (deriv fast) fold point
    rw [(shape.stationary _).mpr (Or.inl rfl), sub_zero] at eq
    unfold bend at lower
    linarith only [eq, mul_lt_mul_of_pos_left lower (sub_pos.mpr mem.1)]
  intro point mem
  have eq := shape.fold_expand (point - fold)
  rw [add_sub_cancel] at eq
  linarith only [eq, mul_le_mul_of_nonneg_left ((tube _ ((inside _ mem).trans_lt two)).1.2.trans
    (by norm_num : (3/5 : ℝ) ≤ 1)) (sq_nonneg (point - fold))]

theorem LocalPrices.gap (prices : LocalPrices fast slow fold height radius size)
    (left : pos ∈ Icc fold (fold + radius)) (right : root ∈ Icc fold (fold + radius))
    (deep : delta ^ 2 ≤ height - fast root) :
    delta * |pos - root| ≤ 4 * |fast pos - fast root| := by
  have away := le_of_sq_le_sq (deep.trans (prices.drop _ right)) (sub_nonneg.mpr right.1)
  have large : delta ≤ pos + root - 2 * fold := by linarith [left.1]
  rcases le_total pos root with early | late
  · rw [abs_of_nonpos (sub_nonpos.mpr early)]
    linarith only [prices.fall left right early, le_abs_self (fast pos - fast root),
      mul_le_mul_of_nonneg_right large (sub_nonneg.mpr early)]
  rw [abs_of_nonneg (sub_nonneg.mpr late)]
  linarith only [prices.fall right left late, neg_le_abs (fast pos - fast root),
    mul_le_mul_of_nonneg_right large (sub_nonneg.mpr late)]

end LongestPeriod.Competitor
