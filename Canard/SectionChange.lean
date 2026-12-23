module

public import Canard.ShallowIncrease

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ} {orbit : Set Plane}
  {entry leave : Plane}

structure SectionChange (fast slow : ℝ → ℝ) (eps bias : ℝ) (entry leave : Plane)
    (target : Plane → ℝ) : Prop where
  center : target (bias, entry.2) = leave.2
  smooth : ∀ᶠ data in 𝓝 (bias, entry.2), ContDiffAt ℝ ∞ target data
  vertical : fderiv ℝ target (bias, entry.2) (0, 1) ≠ 0
  sends : ∀ᶠ data in 𝓝 (bias, entry.2), ∀ trace period, Cycle (field fast slow eps data.1) trace period →
    (entry.1, data.2) ∈ trace → (leave.1, target data) ∈ trace

theorem Cycle.change_section (cycle : Cycle (field fast slow eps bias) orbit duration)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (first : entry ∈ orbit) (last : leave ∈ orbit)
    (before : crossingSpeed fast entry ≠ 0) (after : crossingSpeed fast leave ≠ 0) :
    ∃ target, SectionChange fast slow eps bias entry leave target := by
  obtain ⟨path, sol, rfl, initial, _⟩ := cycle.through first
  obtain ⟨time, rfl⟩ := last
  subst entry
  let left := min time 0 - 1
  let right := max time 0 + 1
  have early : left < 0 := (sub_lt_self _ one_pos).trans_le (min_le_right _ _)
  have late : 0 < right := (le_max_right _ _).trans_lt (lt_add_one _)
  have inside : time ∈ Ioo left right :=
    ⟨(sub_lt_self _ one_pos).trans_le (min_le_left _ _), (le_max_left _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨evolve, flow⟩ := flow_patch shape control early late (path := path) (eps := eps) (bias := bias)
    (fun _ _ => sol _)
  obtain ⟨clock, target, pass⟩ := flow.transit sol inside after
  refine ⟨target, pass.endpoint, pass.smooth.mono fun _ good => good.2, ?_, ?_⟩
  · have tangent := pass.speed_identity flow shape control sol inside
    rw [(vertical_derivative pass.smooth.self_of_nhds.2).deriv] at tangent
    intro zero
    rw [zero, mul_zero] at tangent
    exact (mul_ne_zero (Real.exp_pos _).ne' before) tangent.symm
  have close : Tendsto clock (𝓝 (bias, (path 0).2)) (𝓝 time) :=
    pass.hit ▸ pass.smooth.self_of_nhds.1.continuousAt.tendsto
  filter_upwards [flow.near_launch, pass.arrives, close.eventually (Ioo_mem_nhds inside.1 inside.2)]
    with data follows arrives mem trace period actual point
  obtain ⟨other, solves, rfl, origin, _⟩ := actual.through point
  have smooth := (smooth_field shape.smooth control.smooth eps data.1).of_le
    (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have same := Follows.agree isOpen_Ioo isPreconnected_Ioo follows.2 (second := other)
    (fun _ _ => solves _) (fun _ _ => smooth.contDiffAt) (show (0 : ℝ) ∈ Ioo left right from ⟨early, late⟩)
    (follows.1.trans origin.symm)
  exact ⟨clock data, (same mem).symm.trans arrives⟩

theorem section_regular {target : Plane → ℝ} {base : Plane} {param : ℝ} {data : ℝ → Plane}
    (smooth : ContDiffAt ℝ ∞ target base) (moves : fderiv ℝ target base (0, 1) ≠ 0)
    (diff : DifferentiableAt ℝ data param) (regular : deriv data param ≠ 0) (same : data param = base) :
    deriv (fun value => ((data value).1, target (data value))) param ≠ 0 := by
  subst base
  have first := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt param diff.hasDerivAt
  have second := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt param diff.hasDerivAt
  have tangent : HasDerivAt (fun value => ((data value).1, target (data value)))
      ((deriv data param).1, fderiv ℝ target (data param) (deriv data param)) param := first.prodMk second
  rw [tangent.deriv]
  intro eq
  have horizontal : (deriv data param).1 = 0 := congrArg Prod.fst eq
  have vertical : fderiv ℝ target (data param) (deriv data param) = 0 := congrArg Prod.snd eq
  have form : deriv data param = (deriv data param).2 • ((0, 1) : Plane) := by ext <;> simp [horizontal]
  rw [form, map_smul, smul_eq_mul] at vertical
  exact regular (Prod.ext horizontal ((mul_eq_zero.mp vertical).resolve_right moves))

end LongestPeriod
