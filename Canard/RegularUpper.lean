module

public import Canard.RegularReturn

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper start pos rate limit error size bend : ℝ} {along : Filter Sample}

theorem quadratic_upper (positive : 0 < rate) (tolerance : 0 < error) (size bend limit : ℝ) :
    ∀ᶠ data : Plane in 𝓝 (0, 0), data.2 ≤ data.1 ^ 2 * limit → ∀ change,
      |change - data.2| ≤ size * data.1 ^ 3 →
      change * rate + size * data.1 ^ 3 + bend * change ^ 2 ≤ (limit * rate + error) * data.1 ^ 2 := by
  let bound := fun delta : ℝ => delta ^ 2 * limit + size * delta ^ 3
  let coeff := fun data : Plane => rate + bend * (bound data.1 + data.2) - |bend| * (size * data.1 ^ 3)
  let cost := fun data : Plane => size * data.1 * (rate + 1) + bend * data.1 ^ 2 * (limit + size * data.1) ^ 2
  have good : Continuous coeff := by unfold coeff bound; fun_prop
  have tiny : Continuous cost := by unfold cost; fun_prop
  filter_upwards [(good.tendsto (0, 0)).eventually_const_lt (show 0 < coeff (0, 0) by simpa [coeff, bound] using positive),
    (tiny.tendsto (0, 0)).eventually_lt_const (show cost (0, 0) < error by simpa [cost] using tolerance)]
    with data slope small below change gap
  have le : change ≤ bound data.1 := by unfold bound; linarith [(abs_le.mp gap).2]
  have compare : 0 ≤ rate + bend * (bound data.1 + change) := by
    have diff := (abs_le.mp (show |bend * (change - data.2)| ≤ |bend| * (size * data.1 ^ 3) by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left gap (abs_nonneg _))).1
    unfold coeff at slope
    linarith only [slope, diff]
  have improved := mul_nonneg (sub_nonneg.mpr le) compare
  have remainder := mul_le_mul_of_nonneg_right small.le (sq_nonneg data.1)
  unfold bound at improved
  unfold cost at remainder
  linarith only [improved, remainder]

theorem Cluster.rest_upper (limits : Cluster along fast slow fold height lower upper 0 fold (right fast height) height)
    (inside : start ∈ Ioo 0 height) (port : pos ∈ Ioo fold 0) (high : fast pos < start)
    (early : ∀ᶠ sample in along, sample.leave pos ≤ height + sample.delta ^ 2 * limit) (tolerance : 0 < error) :
    ∀ᶠ sample in along, sample.period ≤ sample.foldCost slow start pos + remainderTime fast slow fold height start +
      (limit * (1 / slow (right fast height)) + error) * sample.delta ^ 2 := by
  obtain ⟨size, bend, _, _, ready⟩ := limits.rest_cost inside port high
  have positive := one_div_pos.mpr ((limits.control.sign limits.control.zero_in limits.control.zero _).2
    limits.shape.right_pos)
  have zero := (limits.leave_limit port).sub_const height
  rw [sub_self] at zero
  have small := (limits.delta.mono_right nhdsWithin_le_nhds).prodMk_nhds zero
  filter_upwards [ready, early, limits.valid, small.eventually (quadratic_upper positive tolerance size bend limit)]
    with sample data before valid bound
  obtain ⟨change, diff, total⟩ := data
  have result := bound (sub_le_iff_le_add'.mpr before) change (by simpa only [valid.delta_cube] using diff)
  rw [valid.delta_cube] at result
  linarith only [result, total]

end LongestPeriod.Competitor
