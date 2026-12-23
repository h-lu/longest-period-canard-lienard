module

public import Canard.FlowWindow
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace LongestPeriod

variable {State : Type} [NormedAddCommGroup State] [NormedSpace ℝ State] {rhs : State → State}
  {path other : ℝ → State} {domain : Set State} {start stop fromTime toTime : ℝ} {bound : ℝ≥0}

theorem Follows.backwards (sol : Follows rhs path (Icc start stop)) :
    Follows (fun state => -rhs state) (fun time => path (-time)) (Icc (-stop) (-start)) := by
  intro time mem
  have valid : -time ∈ Icc start stop := ⟨by linarith [mem.2], by linarith [mem.1]⟩
  apply ((sol _ valid).scomp time (hasDerivAt_id' time).neg).congr_deriv
  simp

theorem Follows.forward_bound (sol : Follows rhs path (Icc start stop))
    (second : Follows rhs other (Icc start stop)) (lip : LipschitzOnWith bound rhs domain)
    (inside : MapsTo path (Icc start stop) domain) (here : MapsTo other (Icc start stop) domain)
    (one : fromTime ∈ Icc start stop) (two : toTime ∈ Icc start stop) (ordered : fromTime ≤ toTime) :
    dist (path toTime) (other toTime) ≤ dist (path fromTime) (other fromTime) * Real.exp (bound * (toTime - fromTime)) := by
  have sub := Icc_subset_Icc one.1 two.2
  have sub' := Ico_subset_Icc_self.trans sub
  exact dist_le_of_trajectories_ODE_of_mem (v := fun _ => rhs) (s := fun _ => domain) (fun _ _ => lip)
    (HasDerivAt.continuousOn fun _ mem => sol _ (sub mem))
    (fun _ mem => (sol _ (sub' mem)).hasDerivWithinAt) (fun _ mem => inside (sub' mem))
    (HasDerivAt.continuousOn fun _ mem => second _ (sub mem))
    (fun _ mem => (second _ (sub' mem)).hasDerivWithinAt) (fun _ mem => here (sub' mem)) le_rfl _
    (right_mem_Icc.mpr ordered)

theorem Follows.distance (sol : Follows rhs path (Icc start stop))
    (second : Follows rhs other (Icc start stop)) (lip : LipschitzOnWith bound rhs domain)
    (inside : MapsTo path (Icc start stop) domain) (here : MapsTo other (Icc start stop) domain)
    (one : fromTime ∈ Icc start stop) (two : toTime ∈ Icc start stop) :
    dist (path toTime) (other toTime) ≤ dist (path fromTime) (other fromTime) * Real.exp (bound * |toTime - fromTime|) := by
  rcases le_total fromTime toTime with ordered | reverse
  · rw [abs_of_nonneg (sub_nonneg.mpr ordered)]
    exact sol.forward_bound second lip inside here one two ordered
  have reversed : LipschitzOnWith bound (fun state => -rhs state) domain := by
    apply LipschitzOnWith.of_dist_le_mul
    intro first mem last here
    simpa using lip.dist_le_mul first mem last here
  have reflect {time : ℝ} (mem : time ∈ Icc (-stop) (-start)) : -time ∈ Icc start stop :=
    ⟨by linarith [mem.2], by linarith [mem.1]⟩
  have result := sol.backwards.forward_bound second.backwards reversed
    (fun _ mem => inside (reflect mem)) (fun _ mem => here (reflect mem))
    ⟨neg_le_neg one.2, neg_le_neg one.1⟩ ⟨neg_le_neg two.2, neg_le_neg two.1⟩ (neg_le_neg reverse)
  simpa only [abs_of_nonpos (sub_nonpos.mpr reverse), neg_sub, neg_sub_neg, neg_neg] using result

end LongestPeriod
