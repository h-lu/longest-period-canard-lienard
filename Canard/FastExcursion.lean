module

public import Canard.MonotoneExclusion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

def overshoot (size high eps : ℝ) := √eps + √eps * high * (2 * size)

variable {fast slow : ℝ → ℝ} {eps bias center size low high duration peak west east start stop level : ℝ}
  {path : ℝ → Plane}

theorem overshoot_limit (size high : ℝ) : Tendsto (overshoot size high) (𝓝[>] 0) (𝓝 0) := by
  have root := (tendsto_id'.mpr (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).sqrt
  change Tendsto (fun eps => overshoot size high eps) (𝓝[>] 0) (𝓝 0)
  simpa [overshoot] using root.add ((root.mul_const high).mul_const (2 * size))

theorem running_bound {coord price : ℝ → ℝ} (positive : 0 < eps) (large : 0 < high) (order : start ≤ stop)
    (coordDiff : Differentiable ℝ coord) (priceDiff : Differentiable ℝ price)
    (grows : ∀ time ∈ Ioo start stop, √eps ≤ deriv coord time)
    (upper : ∀ time ∈ Ioo start stop, deriv price time ≤ eps * high)
    (bounds : coord stop - coord start ≤ 2 * size) : price stop - price start ≤ √eps * high * (2 * size) := by
  have reg := (coordDiff.const_mul (√eps * high)).sub priceDiff
  have mono : MonotoneOn (fun time => √eps * high * coord time - price time) (Icc start stop) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) reg.continuous.continuousOn reg.differentiableOn
    rw [interior_Icc]
    intro time inside
    rw [(((coordDiff time).hasDerivAt.const_mul (√eps * high)).sub (priceDiff time).hasDerivAt).deriv]
    have le := mul_le_mul_of_nonneg_left (grows time inside) (by positivity : 0 ≤ √eps * high)
    apply sub_nonneg.mpr
    exact (upper time inside).trans ((show eps * high = √eps * high * √eps by
      linear_combination -high * Real.sq_sqrt positive.le).trans_le le)
  have step := mono (left_mem_Icc.mpr order) (right_mem_Icc.mpr order) order
  linarith [mul_le_mul_of_nonneg_left bounds (by positivity : 0 ≤ √eps * high)]

namespace Cage
variable (cage : Cage fast slow eps bias center size low high path)
include cage

theorem high_pos : 0 < high := cage.large.trans_le cage.bound

theorem cost_pos : 0 < √eps * high * (2 * size) := by
  have := cage.small.1
  have := cage.high_pos
  have := cage.large
  positivity

theorem vertical_rate (sol : Solves (field fast slow eps bias) path) (time : ℝ) :
    |deriv (altitude path) time| ≤ eps * high := by
  rw [show deriv (altitude path) time = _ from (sol.vertical time).deriv, abs_mul, abs_of_pos cage.small.1]
  exact mul_le_mul_of_nonneg_left (cage.localBound _ (cage.stay time).1).2 cage.small.1.le

theorem interval_width (start stop : ℝ) : abscissa path stop - abscissa path start ≤ 2 * size := by
  linarith [(abs_le.mp (cage.stay stop).1).2, (abs_le.mp (cage.stay start).1).1]

theorem forward_bound (sol : Solves (field fast slow eps bias) path) (order : start ≤ stop)
    (grows : ∀ time ∈ Ioo start stop, √eps ≤ velocity fast path time) :
    |altitude path stop - altitude path start| ≤ √eps * high * (2 * size) := by
  have horizontal : Differentiable ℝ (abscissa path) := fun time => (sol.horizontal time).differentiableAt
  have vertical : Differentiable ℝ (altitude path) := fun time => (sol.vertical time).differentiableAt
  have rate : ∀ time ∈ Ioo start stop, √eps ≤ deriv (abscissa path) time := by
    intro time mem
    exact (grows time mem).trans_eq (sol.horizontal time).deriv.symm
  have one := running_bound cage.small.1 cage.high_pos order horizontal vertical rate
    (fun time _ => (abs_le.mp (cage.vertical_rate sol time)).2) (cage.interval_width start stop)
  have two := running_bound cage.small.1 cage.high_pos order horizontal vertical.neg rate
    (fun time _ => by rw [deriv.neg]; exact neg_le.mp (abs_le.mp (cage.vertical_rate sol time)).1)
    (cage.interval_width start stop)
  simp only [Pi.neg_apply] at two
  exact abs_le.mpr ⟨by linarith, one⟩

theorem backward_bound (sol : Solves (field fast slow eps bias) path) (order : start ≤ stop)
    (falls : ∀ time ∈ Ioo start stop, velocity fast path time ≤ -√eps) :
    altitude path start - altitude path stop ≤ √eps * high * (2 * size) := by
  have horizontal : Differentiable ℝ (abscissa path) := fun time => (sol.horizontal time).differentiableAt
  have vertical : Differentiable ℝ (altitude path) := fun time => (sol.vertical time).differentiableAt
  have rate : ∀ time ∈ Ioo start stop, √eps ≤ deriv (-(abscissa path)) time := by
    intro time mem
    rw [deriv.neg]
    exact le_neg.mp ((sol.horizontal time).deriv.trans_le (falls time mem))
  have two := running_bound cage.small.1 cage.high_pos order horizontal.neg vertical.neg rate
    (fun time _ => by rw [deriv.neg]; exact neg_le.mp (abs_le.mp (cage.vertical_rate sol time)).1)
    (show (-(abscissa path)) stop - (-(abscissa path)) start ≤ 2 * size by
      simpa only [Pi.neg_apply, neg_sub_neg] using cage.interval_width stop start)
  simpa only [Pi.neg_apply, neg_sub_neg] using two

end Cage
end LongestPeriod.Competitor
