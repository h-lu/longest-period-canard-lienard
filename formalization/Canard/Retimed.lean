module

public import Canard.TailLimit
public import Canard.ExitTime

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace LongestPeriod.Passage
open Driven

structure Retimed (fast slow : ℝ → ℝ) (fold delta bias bound : ℝ)
    (coord level cost : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ level 0
  regular : ContinuousOn (deriv level) Window
  positive : ∀ time ∈ Window, 0 < deriv level time
  diff : ∀ time ∈ Window, DifferentiableAt ℝ level time
  coordDiff : ∀ time ∈ Window, HasDerivAt coord
    (slope fast slow fold (inner delta bias) (level time) (coord time) * deriv level time) time
  costDiff : ∀ time ∈ Window, HasDerivAt cost
    ((speed slow fold (inner delta bias) (coord time))⁻¹ * deriv level time) time
  bounded : ∀ time ∈ Window, |coord time| ≤ bound
  increasing : StrictMonoOn coord Window
  last : coord 1 = bound

variable {fast slow path coord level cost : ℝ → ℝ} {fold height lower upper delta bias bound initial stop : ℝ}

theorem Departure.density (departure : Departure fast slow fold delta bias bound initial stop path)
    (control : H2 slow fold lower upper) (box : ExitBox fast slow fold delta bias bound) :
    ContinuousOn (fun arg => (speed slow fold (inner delta bias) (path arg))⁻¹) (Icc 0 stop) := by
  have cont := HasDerivAt.continuousOn departure.equation
  have smooth := control.smooth.continuous
  apply ContinuousOn.inv₀
  · unfold speed inner; fun_prop
  · exact fun _ mem => ((by norm_num : (0 : ℝ) < 1/2).trans_le (box.drift _ (departure.bounded mem)).1).ne'

namespace Retimed

variable (arc : Retimed fast slow fold delta bias bound coord level cost)
include arc

theorem level_cont : ContinuousOn level Window :=
  fun time mem => (arc.diff time mem).continuousAt.continuousWithinAt

theorem rises : StrictMonoOn level Window :=
  strictMonoOn_of_deriv_pos (convex_Icc ..) arc.level_cont (fun _ mem => arc.positive _ (interior_subset mem))

theorem agrees (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : ExitBox fast slow fold delta bias bound)
    (departure : Departure fast slow fold delta bias bound initial stop path)
    (same : coord 0 = path (level 0)) {finish : ℝ} (member : finish ∈ Window) (short : level finish ≤ stop) :
    EqOn coord (path ∘ level) (Icc 0 finish) := by
  have sub := Icc_subset_Icc_right (b := (0 : ℝ)) member.2
  have valid : MapsTo level (Icc 0 finish) (Icc 0 stop) := fun _ mem =>
    ⟨arc.nonneg.trans (arc.rises.monotoneOn (left_mem_Icc.mpr zero_le_one) (sub mem) mem.1),
      (arc.rises.monotoneOn (sub mem) member mem.2).trans short⟩
  obtain ⟨boundLip, lip⟩ := (box.regular shape control stop).lipschitz
  obtain ⟨size, controls⟩ := isCompact_Icc.exists_bound_of_continuousOn arc.regular
  have pos : 0 ≤ size := (norm_nonneg _).trans (controls 0 (left_mem_Icc.mpr zero_le_one))
  let ceiling : NNReal := ⟨size, pos⟩
  let flow := fun time value => slope fast slow fold (inner delta bias) (level time) value * deriv level time
  have lipschitz (time : ℝ) (mem : time ∈ Ico 0 finish) :
      LipschitzOnWith (boundLip * ceiling) (flow time) (Icc (-bound) bound) := by
    have arg := Ico_subset_Icc_self mem
    apply LipschitzOnWith.of_dist_le_mul
    intro first inside second near
    have left := (lip _ (valid arg)).dist_le_mul first inside second near
    have right := controls _ (sub arg)
    rw [Real.norm_eq_abs] at right
    change _ ≤ (boundLip : ℝ) * size * dist first second
    simp only [flow, Real.dist_eq, ← sub_mul, abs_mul] at left ⊢
    rw [mul_right_comm (boundLip : ℝ) size]
    exact mul_le_mul left right (abs_nonneg _) (by positivity)
  refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => Icc (-bound) bound) lipschitz
    ((HasDerivAt.continuousOn arc.coordDiff).mono sub)
    (fun _ mem => (arc.coordDiff _ (sub (Ico_subset_Icc_self mem))).hasDerivWithinAt)
    (fun _ mem => abs_le.mp (arc.bounded _ (sub (Ico_subset_Icc_self mem))))
    ((HasDerivAt.continuousOn departure.equation).comp (arc.level_cont.mono sub) valid) ?_
    (fun _ mem => abs_le.mp (departure.bounded (valid (Ico_subset_Icc_self mem)))) same
  intro time mem
  have arg := Ico_subset_Icc_self mem
  exact ((departure.equation _ (valid arg)).comp time (arc.diff time (sub arg)).hasDerivAt).hasDerivWithinAt

theorem identify (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : ExitBox fast slow fold delta bias bound)
    (departure : Departure fast slow fold delta bias bound initial stop path)
    (before : level 0 ≤ stop) (same : coord 0 = path (level 0)) :
    level 1 = stop ∧ EqOn coord (path ∘ level) Window := by
  have start : (0 : ℝ) ∈ Window := left_mem_Icc.mpr zero_le_one
  have last : (1 : ℝ) ∈ Window := right_mem_Icc.mpr zero_le_one
  have short : level 1 ≤ stop := by
    by_contra! above
    obtain ⟨finish, mem, atStop⟩ := intermediate_value_Icc zero_le_one arc.level_cont
      (show stop ∈ Icc (level 0) (level 1) from ⟨before, above.le⟩)
    have linked := arc.agrees shape control box departure same mem atStop.le (right_mem_Icc.mpr mem.1)
    rw [Function.comp_apply, atStop, departure.last, ← arc.last] at linked
    exact above.ne (atStop.symm.trans (congrArg level (arc.increasing.injOn mem last linked)))
  have eq := arc.agrees shape control box departure same last short
  refine ⟨departure.rising.injOn ⟨arc.nonneg.trans (arc.rises.monotoneOn start last zero_le_one), short⟩
    (right_mem_Icc.mpr departure.pos.le) ?_, eq⟩
  exact (eq last).symm.trans (arc.last.trans departure.last.symm)

theorem total (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : ExitBox fast slow fold delta bias bound)
    (departure : Departure fast slow fold delta bias bound initial stop path)
    (before : level 0 ≤ stop) (same : coord 0 = path (level 0))
    (start : cost 0 = elapsed slow fold delta bias path 0 (level 0)) :
    level 1 = stop ∧ cost 1 = elapsed slow fold delta bias path 0 stop := by
  obtain ⟨finish, eq⟩ := arc.identify shape control box departure before same
  let weight := fun arg => (speed slow fold (inner delta bias) (path arg))⁻¹
  have cont : ContinuousOn weight (Icc 0 stop) := departure.density control box
  have valid : MapsTo level Window (Icc 0 stop) := fun _ mem =>
    ⟨arc.nonneg.trans (arc.rises.monotoneOn (left_mem_Icc.mpr zero_le_one) mem mem.1),
      (arc.rises.monotoneOn mem (right_mem_Icc.mpr zero_le_one) mem.2).trans_eq finish⟩
  have contWeight := cont.comp arc.level_cont valid
  have diff (time : ℝ) (mem : time ∈ uIcc (0 : ℝ) 1) : HasDerivAt cost ((weight ∘ level) time * deriv level time) time := by
    rw [uIcc_of_le zero_le_one] at mem
    have derivation := arc.costDiff time mem
    rw [eq mem] at derivation
    exact derivation
  have integrable := (contWeight.mul arc.regular).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have change := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1) (g := weight)
    (f := level) (f' := deriv level)
    (by rw [uIcc_of_le zero_le_one]; exact fun _ mem => (arc.diff _ mem).hasDerivAt)
    (by rw [uIcc_of_le zero_le_one]; exact arc.regular)
    (by rw [uIcc_of_le zero_le_one]; exact cont.mono valid.image_subset)
  rw [finish, intervalIntegral.integral_eq_sub_of_hasDerivAt diff integrable, start] at change
  refine ⟨finish, ?_⟩
  change cost 1 = ∫ arg in (0 : ℝ)..stop, weight arg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cont.mono (Icc_subset_Icc_right before)).intervalIntegrable_of_Icc arc.nonneg)
    ((cont.mono (Icc_subset_Icc_left arc.nonneg)).intervalIntegrable_of_Icc before), ← change]
  exact (add_sub_cancel _ _).symm

end Retimed
end LongestPeriod.Passage
