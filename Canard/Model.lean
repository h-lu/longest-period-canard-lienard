module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod

abbrev Plane := ℝ × ℝ

def field (fast slow : ℝ → ℝ) (eps bias : ℝ) (point : Plane) : Plane :=
  (point.2 - fast point.1, eps * (bias - slow point.1))

def cubic (pos : ℝ) : ℝ := pos ^ 2 / 2 + pos ^ 3 / 3

def Solves (rhs : Plane → Plane) (path : ℝ → Plane) : Prop :=
  ∀ time, HasDerivAt path (rhs (path time)) time

def periods (path : ℝ → Plane) : Set ℝ :=
  {duration | 0 < duration ∧ Function.Periodic path duration}

def Cycle (rhs : Plane → Plane) (trace : Set Plane) (duration : ℝ) : Prop :=
  ∃ path : ℝ → Plane, Solves rhs path ∧ range path = trace ∧
    (∃ time, path time ≠ path 0) ∧ IsLeast (periods path) duration

theorem smooth_field {fast slow : ℝ → ℝ} (hf : ContDiff ℝ ∞ fast) (hs : ContDiff ℝ ∞ slow)
    (eps bias : ℝ) : ContDiff ℝ ∞ (field fast slow eps bias) := by
  unfold field
  fun_prop

theorem smooth_cubic : ContDiff ℝ ∞ cubic := by
  unfold cubic
  fun_prop

variable {rhs : Plane → Plane} {path other : ℝ → Plane} {duration : ℝ} {trace : Set Plane}

theorem Solves.continuous (sol : Solves rhs path) : Continuous path :=
  continuous_iff_continuousAt.mpr fun time => (sol time).continuousAt

theorem Solves.shift (sol : Solves rhs path) (phase : ℝ) :
    Solves rhs (fun time => path (time + phase)) := by
  intro time
  have derivative : HasDerivAt (fun point : ℝ => point + phase) 1 time :=
    (hasDerivAt_id' time).add_const phase
  simpa only [one_smul, Function.comp_def] using (sol (time + phase)).scomp time derivative

theorem Solves.compact (sol : Solves rhs path) (period : duration ∈ periods path) :
    IsCompact (range path) := by
  rw [← period.2.image_Icc period.1 0]
  exact isCompact_Icc.image sol.continuous

theorem Solves.shift_iff (smooth : ContDiff ℝ 1 rhs) (sol : Solves rhs path)
    (period : duration ∈ periods path) (second : Solves rhs other) :
    range path = range other ↔ ∃ phase : ℝ, ∀ time, other time = path (time + phase) := by
  constructor
  · intro same
    obtain ⟨phase, initial⟩ : other 0 ∈ range path := same.symm ▸ mem_range_self (f := other) 0
    obtain ⟨bound, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (sol.compact period) smooth.locallyLipschitz.locallyLipschitzOn
    refine ⟨phase, congrFun (ODE_solution_unique_univ (v := fun _ => rhs)
      (s := fun _ => range path) (t₀ := 0) (K := bound) (fun _ => lip)
      (fun time => ⟨second time, same.symm ▸ mem_range_self (f := other) time⟩)
      (g := fun time => path (time + phase))
      (fun time => ⟨sol.shift phase time, mem_range_self _⟩) ?_)⟩
    simpa using initial.symm
  · rintro ⟨phase, shift⟩
    ext point
    constructor
    · rintro ⟨time, rfl⟩
      exact ⟨time - phase, by rw [shift, sub_add_cancel]⟩
    · rintro ⟨time, rfl⟩
      exact ⟨time + phase, (shift time).symm⟩

theorem Solves.regular (smooth : ContDiff ℝ 1 rhs) (sol : Solves rhs path)
    (period : duration ∈ periods path) (nonconst : ∃ time, path time ≠ path 0)
    (time : ℝ) : rhs (path time) ≠ 0 := by
  intro stationary
  obtain ⟨bound, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (sol.compact period) smooth.locallyLipschitz.locallyLipschitzOn
  have fixed := ODE_solution_unique_univ (v := fun _ => rhs) (s := fun _ => range path)
    (t₀ := time) (K := bound) (fun _ => lip) (f := path) (g := fun _ => path time)
    (fun point => ⟨sol point, mem_range_self _⟩)
    (fun point => ⟨by rw [stationary]; exact hasDerivAt_const point _, mem_range_self _⟩) rfl
  obtain ⟨point, different⟩ := nonconst
  exact different (by rw [fixed])

theorem periods_shift (phase : ℝ) (shift : ∀ time, other time = path (time + phase)) :
    periods path = periods other := by
  ext candidate
  apply and_congr_right
  intro _
  constructor
  · intro per time
    rw [shift, shift, add_right_comm, per]
  · intro per time
    have eq := per (time - phase)
    rwa [shift, shift, add_right_comm, sub_add_cancel] at eq

theorem Cycle.period_unique {secondDuration : ℝ} (smooth : ContDiff ℝ 1 rhs)
    (first : Cycle rhs trace duration) (second : Cycle rhs trace secondDuration) :
    duration = secondDuration := by
  obtain ⟨path, sol, firstRange, _, least⟩ := first
  obtain ⟨other, sol', otherRange, _, least'⟩ := second
  obtain ⟨phase, shift⟩ := (Solves.shift_iff smooth sol least.1 sol').mp
    (firstRange.trans otherRange.symm)
  rw [← periods_shift phase shift] at least'
  exact least.unique least'

theorem Cycle.compact (cycle : Cycle rhs trace duration) : IsCompact trace := by
  obtain ⟨_, sol, rfl, _, least⟩ := cycle
  exact sol.compact least.1

theorem Cycle.nonempty (cycle : Cycle rhs trace duration) : trace.Nonempty := by
  obtain ⟨path, _, rfl, _⟩ := cycle
  exact range_nonempty path

namespace I41Port


lemma hasDerivAt_ne_zero_eventually_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : E} (hd : HasDerivAt γ v 0) (hv : v ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo 0 ε, γ t ≠ γ 0 := by
  have h := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hd)
    (c := ‖v‖ / 2) (by positivity)
  rw [Metric.nhds_basis_ball.eventually_iff] at h
  obtain ⟨ε, hε, hbound⟩ := h
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hbt := hbound (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2)
  simp only [zero_add] at hbt
  intro heq
  rw [heq, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hbt
  have : ‖v‖ * t ≤ (‖v‖ / 2) * t := by simpa [mul_comm] using hbt
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith [ht.1]

end I41Port

theorem Solves.exists_least (smooth : ContDiff ℝ 1 rhs) (sol : Solves rhs path)
    (period : duration ∈ periods path) (nonconst : ∃ time, path time ≠ path 0) :
    ∃ least, IsLeast (periods path) least := by
  obtain ⟨radius, positive, separated⟩ := I41Port.hasDerivAt_ne_zero_eventually_ne
    (sol 0) (Solves.regular smooth sol period nonconst 0)
  have lower : ∀ candidate ∈ periods path, radius ≤ candidate := by
    intro candidate valid
    by_contra! small
    exact separated candidate ⟨valid.1, small⟩ (by simpa using valid.2 0)
  let candidates := Icc radius duration ∩ {value | Function.Periodic path value}
  have closed : IsClosed {value | Function.Periodic path value} := by
    have eq : {value | Function.Periodic path value} =
        ⋂ time : ℝ, {value | path (time + value) = path time} := by
      ext value
      simp [Function.Periodic]
    rw [eq]
    exact isClosed_iInter fun _ => isClosed_eq
      (sol.continuous.comp (continuous_const.add continuous_id)) continuous_const
  have compact : IsCompact candidates := isCompact_Icc.inter_right closed
  have nonempty : candidates.Nonempty := ⟨duration, ⟨lower _ period, le_rfl⟩, period.2⟩
  have attained := compact.sInf_mem nonempty
  refine ⟨sInf candidates, ⟨positive.trans_le attained.1.1, attained.2⟩, ?_⟩
  intro candidate valid
  rcases le_total candidate duration with inside | beyond
  · exact csInf_le compact.bddBelow ⟨⟨lower _ valid, inside⟩, valid.2⟩
  · exact attained.1.2.trans beyond

theorem cycle_iff_periodic (smooth : ContDiff ℝ 1 rhs) :
    (∃ duration, Cycle rhs trace duration) ↔
    ∃ path : ℝ → Plane, Solves rhs path ∧ range path = trace ∧
      (∃ time, path time ≠ path 0) ∧ (periods path).Nonempty := by
  constructor
  · rintro ⟨duration, path, sol, image, nonconst, least⟩
    exact ⟨path, sol, image, nonconst, duration, least.1⟩
  · rintro ⟨path, sol, image, nonconst, duration, period⟩
    obtain ⟨least, minimal⟩ := Solves.exists_least smooth sol period nonconst
    exact ⟨least, path, sol, image, nonconst, minimal⟩

theorem Solves.injOn_period (smooth : ContDiff ℝ 1 rhs) (sol : Solves rhs path)
    (least : IsLeast (periods path) duration) : InjOn path (Ico 0 duration) := by
  have distinct : ∀ first ∈ Ico 0 duration, ∀ second ∈ Ico 0 duration,
      first < second → path first ≠ path second := by
    intro first hf second hs ordered eq
    obtain ⟨bound, lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (sol.compact least.1) smooth.locallyLipschitz.locallyLipschitzOn
    have per : Function.Periodic path (second - first) := by
      exact congrFun (ODE_solution_unique_univ (v := fun _ => rhs) (s := fun _ => range path)
        (t₀ := first) (K := bound) (fun _ => lip) (f := fun time => path (time + (second - first)))
        (g := path) (fun time => ⟨sol.shift _ time, mem_range_self _⟩)
        (fun time => ⟨sol time, mem_range_self _⟩) (by rw [add_sub_cancel, eq]))
    exact (not_lt.mpr (least.2 ⟨sub_pos.mpr ordered, per⟩))
      ((sub_le_self second hf.1).trans_lt hs.2)
  intro first hf second hs same
  exact le_antisymm (le_of_not_gt fun gt => distinct _ hs _ hf gt same.symm)
    (le_of_not_gt fun gt => distinct _ hf _ hs gt same)

end LongestPeriod
