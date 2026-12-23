module

public import Canard.LocalDrift

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Competitor
open Passage Varying

abbrev Trial := Sample × ℝ

variable {fast slow : ℝ → ℝ} {fold height lower upper size price boundary : ℝ}
  {route : Route fast slow fold height} {charts : Sample → Outlet.ChartData} {sample : Sample} {info : Outlet.ChartData}

def trialFilter (route : Route fast slow fold height) (lower upper boundary : ℝ) :=
  tests (shallow fast slow fold height lower upper boundary) (outlet route)

def original (route : Route fast slow fold height) := Varying.origin (outlet route)

def width (trial : Trial) := trial.1.delta

def shift (route : Route fast slow fold height) := Varying.step (outlet route)

def setting (charts : Sample → Outlet.ChartData) (trial : Trial) := (charts trial.1).solve trial.2

def details (charts : Sample → Outlet.ChartData) (trial : Trial) := (charts trial.1).atLevel trial.2

def input (route : Route fast slow fold height) (charts : Sample → Outlet.ChartData) (trial : Trial) :=
  (charts trial.1).start route trial.2

def entry (route : Route fast slow fold height) (charts : Sample → Outlet.ChartData) (trial : Trial) :=
  (details charts trial).jump route.port

def jumpCost (route : Route fast slow fold height) (charts : Sample → Outlet.ChartData) (trial : Trial) :=
  width trial ^ 3 * Jump.integral fast (fun _ => 1) (details charts trial).jump (fold + route.radius) route.port

theorem Charted.changed (record : Charted route lower upper size price sample info)
    {func : Plane → ℝ} {bound : ℝ}
    (smooth : ContDiffAt ℝ ∞ func (outlet route sample, sample.bias))
    (budget : |fderiv ℝ func (outlet route sample, sample.bias) (0, 1)| ≤ bound) :
    DifferentiableAt ℝ (fun value => func (Outlet.track info.solve value)) (outlet route sample) ∧
    |deriv (fun value => func (Outlet.track info.solve value)) (outlet route sample) -
      fderiv ℝ func (outlet route sample, sample.bias) (1, 0)| ≤ |deriv info.solve (outlet route sample)| * bound := by
  have diff := (record.solved.sectionEq.smooth.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have tangent : HasDerivAt (Outlet.track info.solve) (1, deriv info.solve (outlet route sample))
      (outlet route sample) := (hasDerivAt_id' _).prodMk diff
  have ready := smooth.differentiableAt (by simp)
  rw [← record.solved.base] at ready
  have change := ready.hasFDerivAt.comp_hasDerivAt _ tangent
  simp only [Function.comp_def] at change
  refine ⟨change.differentiableAt, ?_⟩
  let value := deriv info.solve (outlet route sample)
  rw [change.deriv, record.solved.base, show ((1, value) : Plane) = (1, 0) + value • ((0, 1) : Plane) by ext <;> simp,
    map_add, map_smul, smul_eq_mul, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_left budget (abs_nonneg value)

namespace Catalog
variable (family : Catalog route lower upper boundary size price charts)
include family

theorem limits : Cluster (shallow fast slow fold height lower upper boundary) fast slow fold height lower upper
    0 fold (right fast height) height := shallow_cluster family.shape family.control boundary

theorem small : Tendsto width (trialFilter route lower upper boundary) (𝓝[>] 0) :=
  family.limits.delta.comp (source (outlet route))

theorem flat (degree : ℕ) : Tendsto (fun sample => deriv (charts sample).solve (outlet route sample) /
    (sample.delta ^ 3) ^ degree) (shallow fast slow fold height lower upper boundary) (𝓝 0) := by
  have upper := ((route.gain_small degree).comp (Branch.cube_pos_limit family.limits.delta)).const_mul 4
  rw [mul_zero] at upper
  refine squeeze_zero_norm' ?_ upper
  filter_upwards [family.covers] with sample record
  have positive := pow_pos record.valid.delta_pos 3
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos positive degree), Function.comp_apply, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right record.solved.speed (pow_pos positive degree).le

theorem bias_change : Tendsto (fun sample => deriv (charts sample).solve (outlet route sample))
    (shallow fast slow fold height lower upper boundary) (𝓝 0) := by simpa using family.flat 0

theorem bias_drift : Drift (trialFilter route lower upper boundary) (fun trial => shift route trial * width trial ^ 3)
    (setting charts ∘ original route) (setting charts) 0 := by
  apply (Varying.drift_iff (sizes := fun sample => sample.delta ^ 3) (values := setting charts)
    (family.covers.mono fun _ record => record.solved.sectionEq.smooth.self_of_nhds.differentiableAt (by simp))).mpr
  simpa only [pow_one, setting] using family.flat 1

theorem tiny : Tendsto (setting charts) (trialFilter route lower upper boundary) (𝓝 0) := by
  have limit := family.limits.bias_limit
  rw [family.control.zero] at limit
  apply Varying.limit (base := outlet route)
  · exact family.covers.mono fun _ record => record.solved.sectionEq.smooth.self_of_nhds.continuousAt
  exact limit.congr' (family.covers.mono fun _ record => record.solved.sectionEq.center.symm)

theorem input_change : Response (shallow fast slow fold height lower upper boundary) (outlet route)
    (input route charts) 0 := by
  have cheap := (Outlet.attenuation_zero (show 0 < span height (height - route.eta) from
    half_pos (sub_pos.mpr route.sections.high.2)) route.radius).comp family.limits.delta
  have estimate := cheap.add (family.bias_change.abs.mul_const (Outlet.motionBudget size route.radius))
  rw [abs_zero, zero_mul, add_zero] at estimate
  apply (Varying.response_iff (family.covers.mono fun _ record =>
    (record.changed record.measured.chart.smooth.self_of_nhds.1 record.measured.budget.drift).1)).mpr
  refine squeeze_zero_norm' ?_ estimate
  filter_upwards [family.covers] with sample record
  have bound := (record.changed record.measured.chart.smooth.self_of_nhds.1 record.measured.budget.drift).2
  rw [Real.norm_eq_abs]
  have combine {actual reference first last : ℝ} (one : |reference| ≤ first) (two : |actual - reference| ≤ last) :
      |actual| ≤ first + last := by
    have est := abs_sub_le actual reference 0
    simp only [sub_zero] at est
    linarith
  exact combine record.measured.budget.entry bound

theorem fold_price : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
    DifferentiableAt ℝ ((charts sample).cost route) (outlet route sample) ∧
      1/8 < deriv ((charts sample).cost route) (outlet route sample) := by
  have upper := family.bias_change.abs.mul_const (Outlet.timeBudget size route.radius price)
  rw [abs_zero, zero_mul] at upper
  filter_upwards [family.covers, upper.eventually_lt_const (by norm_num : (0 : ℝ) < 1/8)]
    with sample record small
  obtain ⟨diff, bound⟩ := record.changed record.measured.chart.smooth.self_of_nhds.2 record.measured.budget.time
  refine ⟨diff, ?_⟩
  have enough := (abs_lt.mp (bound.trans_lt small)).1
  exact lt_of_eq_of_lt (by norm_num : (1 : ℝ)/8 = -(1/8) + 1/4)
    ((add_le_add_right record.measured.rising _).trans_lt (lt_sub_iff_add_lt.mp enough))

end Catalog
end LongestPeriod.Competitor
