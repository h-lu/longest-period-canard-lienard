module

public import Canard.Departure
public import Canard.ExitHeight

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod.Passage

structure RegularPole (reference : ℝ → ℝ) (pole : ℝ) : Prop where
  positive : 0 < pole
  regular : ∃ start < 0, ∀ time ∈ Ico start pole,
    HasDerivAt reference (time + reference time ^ 2 / 2) time
  diverges : Tendsto reference (𝓝[<] pole) atTop

theorem airy_pole : RegularPole Airy.airyX Airy.airyPole :=
  ⟨Airy.attracting_branch.1, ⟨-1, by norm_num, fun _ mem => Airy.attracting_branch.2.1 _ mem.2⟩,
    Airy.attracting_branch.2.2.2.1⟩

theorem trajectory_pole (basis : Airy.Basis) (initial : ℝ) :
    RegularPole (basis.trajectory initial) (basis.exitMap initial) := by
  refine ⟨basis.exit_positive initial, ?_, basis.trajectory_pole initial⟩
  have continuous : Continuous (fun time => basis.start initial (Airy.argument time)) :=
    (basis.start_eq initial).continuous.comp (by unfold Airy.argument; fun_prop)
  have near := (continuous.tendsto 0).eventually_ne (show basis.start initial (Airy.argument 0) ≠ 0 by
    simp [Airy.argument, basis.start_unit])
  obtain ⟨bottom, _, zero, included⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨start, above, below⟩ := exists_between zero.1
  refine ⟨start, below, ?_⟩
  intro time inside
  rcases le_or_gt 0 time with nonneg | neg
  · exact basis.trajectory_diff initial ⟨nonneg, inside.2⟩
  · exact (basis.start_eq initial).profile_diff (included ⟨above.trans_le inside.1, neg.trans zero.2⟩)

variable {fast slow reference path other : ℝ → ℝ} {fold height lower upper delta bias initial bound : ℝ}
  {start stop cut pole : ℝ} {data : Parameters}

theorem projected_equation {curve : ℝ → Plane} (before : start < 0) (after : 0 < stop)
    (zero : (curve 0).1 = 0) (eq : Follows (fun state => rhs fast slow fold (data, state)) curve (Ioo start stop)) :
    EquationOn fast slow fold data (fun time => (curve time).2) (Ioo start stop) := by
  have diff (time : ℝ) (mem : time ∈ Ioo start stop) : HasDerivAt (fun arg => (curve arg).1 - arg) 0 time := by
    have first : HasDerivAt (fun arg => (curve arg).1) 1 time :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt time (eq time mem)
    exact (first.fun_sub (hasDerivAt_id' time)).congr_deriv (sub_self _)
  intro time member
  have same := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ mem => (diff _ mem).differentiableAt.differentiableWithinAt)
    (fun _ mem => (diff _ mem).deriv) member (show (0 : ℝ) ∈ Ioo start stop from ⟨before, after⟩)
  rw [zero, sub_zero] at same
  have second : HasDerivAt (fun arg => (curve arg).2) (slope fast slow fold data (curve time).1 (curve time).2) time :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt time (eq time member)
  rwa [sub_eq_zero.mp same] at second

def initialData (input : Parameters × ℝ) : Parameters × Plane := (input.1, 0, input.2)

theorem local_family (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (before : start < 0) (after : 0 < stop)
    (positive : ∀ time ∈ Icc start stop, 0 < speed slow fold data (reference time))
    (eq : EquationOn fast slow fold data reference (Icc start stop)) :
    ∃ paths : Parameters × ℝ → ℝ → ℝ,
      (∀ᶠ input in 𝓝 (data, reference 0), paths input 0 = input.2 ∧
        EquationOn fast slow fold input.1 (paths input) (Ioo start stop) ∧
        ∀ time ∈ Icc start stop, 0 < speed slow fold input.1 (paths input time)) ∧
      TendstoUniformlyOn paths reference (𝓝 (data, reference 0)) (Icc start stop) ∧
      ∀ time ∈ Ioo start stop, ContDiffAt ℝ ∞ (fun pair : ℝ × Parameters × ℝ => paths pair.2 pair.1)
        (time, data, reference 0) := by
  obtain ⟨curves, solutions, uniform, smooth⟩ := window_solution (param := data) (reference := graph reference)
    before after (domain_open control) (rhs_smooth shape control) positive eq.follows
  have lift : Tendsto initialData (𝓝 (data, reference 0)) (𝓝 (data, graph reference 0)) :=
    (show Continuous initialData by unfold initialData; fun_prop).tendsto _
  refine ⟨fun input time => (curves (initialData input) time).2, ?_, ?_, ?_⟩
  · filter_upwards [lift.eventually solutions] with input solution
    exact ⟨congrArg Prod.snd solution.1,
      projected_equation before after (congrArg Prod.fst solution.1) solution.2.1, solution.2.2⟩
  · refine tendstoUniformlyOn_iff.mpr fun radius pos => ?_
    filter_upwards [lift.eventually (tendstoUniformlyOn_iff.mp uniform radius pos)] with input close
    intro time inside
    have bound := close time inside
    rw [Prod.dist_eq] at bound
    exact (le_max_right _ _).trans_lt bound
  · intro time member
    have arranges : ContDiffAt ℝ ∞ (fun pair : ℝ × Parameters × ℝ => (pair.1, initialData pair.2))
        (time, data, reference 0) := by unfold initialData; fun_prop
    have pulled := (smooth time member).snd.comp (time, data, reference 0)
      (f := fun pair : ℝ × Parameters × ℝ => (pair.1, initialData pair.2)) arranges
    exact pulled

theorem ExitBox.agree (box : ExitBox fast slow fold delta bias bound)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (order : 0 ≤ stop)
    (firstEq : EquationOn fast slow fold (inner delta bias) path (Icc 0 stop))
    (secondEq : EquationOn fast slow fold (inner delta bias) other (Icc 0 stop))
    (firstIn : ∀ time ∈ Icc 0 stop, |path time| ≤ bound) (secondIn : ∀ time ∈ Icc 0 stop, |other time| ≤ bound)
    (same : path 0 = other 0) : EqOn path other (Icc 0 stop) := by
  have regular := box.regular shape control stop
  have left : MapsTo path (Icc 0 stop) (Icc (-bound) bound) := fun _ mem => abs_le.mp (firstIn _ mem)
  have right : MapsTo other (Icc 0 stop) (Icc (-bound) bound) := fun _ mem => abs_le.mp (secondIn _ mem)
  intro time mem
  exact le_antisymm
    (regular.compare order firstEq secondEq same.le left right (fun _ _ => le_rfl) (fun _ _ => le_rfl) time mem)
    (regular.compare order secondEq firstEq same.ge right left (fun _ _ => le_rfl) (fun _ _ => le_rfl) time mem)

theorem Departure.matches (departure : Departure fast slow fold delta bias bound initial stop path)
    (box : ExitBox fast slow fold delta bias bound) (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (order : 0 ≤ cut) (eq : EquationOn fast slow fold (inner delta bias) other (Icc 0 cut))
    (inside : ∀ time ∈ Icc 0 cut, |other time| < bound) (same : other 0 = initial) :
    cut < stop ∧ EqOn path other (Icc 0 cut) := by
  have later : cut < stop := by
    by_contra! le
    have sub := Icc_subset_Icc (le_refl (0 : ℝ)) le
    have agree := box.agree (path := path) (other := other) shape control departure.pos.le departure.equation
      (fun _ mem => eq _ (sub mem)) (fun _ mem => departure.bounded mem)
      (fun _ mem => (inside _ (sub mem)).le) (departure.first.trans same.symm)
    have final := agree (right_mem_Icc.mpr departure.pos.le)
    exact (abs_lt.mp (inside stop ⟨departure.pos.le, le⟩)).2.ne (final.symm.trans departure.last)
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) later.le
  exact ⟨later, box.agree shape control order (fun _ mem => departure.equation _ (sub mem)) eq
    (fun _ mem => departure.bounded (sub mem)) (fun _ mem => (inside _ mem).le) (departure.first.trans same.symm)⟩

end LongestPeriod.Passage
