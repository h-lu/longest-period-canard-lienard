module

public import Canard.ExitLimit

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def poleHeight (reference : ℝ → ℝ) (pole : ℝ) := Function.invFunOn reference (Ico 0 pole)

variable {reference : ℝ → ℝ} {pole level coord : ℝ}

namespace RegularPole
variable (model : RegularPole reference pole)
include model

theorem diff (inside : level ∈ Ico 0 pole) : HasDerivAt reference (level + reference level ^ 2 / 2) level := by
  obtain ⟨start, neg, regular⟩ := model.regular
  exact regular _ ⟨neg.le.trans inside.1, inside.2⟩

theorem increasing : StrictMonoOn reference (Ico 0 pole) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico ..) (HasDerivAt.continuousOn (fun _ mem => model.diff mem))
  intro time mem
  rw [(model.diff (interior_subset mem)).deriv]
  rw [interior_Ico] at mem
  exact add_pos_of_pos_of_nonneg mem.1 (by positivity)

theorem cancel (inside : level ∈ Ico 0 pole) : poleHeight reference pole (reference level) = level :=
  model.increasing.injOn.leftInvOn_invFunOn inside

theorem inverse_spec (large : reference 0 < coord) :
    poleHeight reference pole coord ∈ Ioo 0 pole ∧ reference (poleHeight reference pole coord) = coord := by
  obtain ⟨level, inside, above⟩ := model.high coord
  have sub : Icc 0 level ⊆ Ico 0 pole := Icc_subset_Ico_right inside.2
  obtain ⟨hit, mem, eq⟩ := intermediate_value_Icc inside.1
    (HasDerivAt.continuousOn fun _ arg => model.diff (sub arg)) (show coord ∈ Icc (reference 0) (reference level) from
      ⟨large.le, above.le⟩)
  rw [← eq, model.cancel (sub mem)]
  exact ⟨⟨mem.1.lt_of_ne (fun same => large.ne ((congrArg reference same).trans eq)), (sub mem).2⟩, rfl⟩

theorem inverse_cont (large : reference 0 < coord) : ContinuousAt (poleHeight reference pole) coord := by
  obtain ⟨inside, eq⟩ := model.inverse_spec large
  have mem := Ioo_subset_Ico_self inside
  apply tendsto_order.mpr
  constructor
  · intro low below
    obtain ⟨time, good, before⟩ := exists_between (max_lt below inside.1)
    have here : time ∈ Ico 0 pole := ⟨(max_lt_iff.mp good).2.le, before.trans inside.2⟩
    have high := (model.increasing here mem before).trans_eq eq
    filter_upwards [eventually_gt_nhds large, eventually_gt_nhds high] with arg valid after
    obtain ⟨loc, value⟩ := model.inverse_spec valid
    exact (max_lt_iff.mp good).1.trans ((model.increasing.lt_iff_lt here (Ioo_subset_Ico_self loc)).mp
      (after.trans_eq value.symm))
  intro high above
  obtain ⟨time, after, good⟩ := exists_between (lt_min above inside.2)
  have here : time ∈ Ico 0 pole := ⟨(inside.1.trans after).le, (lt_min_iff.mp good).2⟩
  have low := eq.symm.trans_lt (model.increasing mem here after)
  filter_upwards [eventually_gt_nhds large, eventually_lt_nhds low] with arg valid before
  obtain ⟨loc, value⟩ := model.inverse_spec valid
  exact ((model.increasing.lt_iff_lt (Ioo_subset_Ico_self loc) here).mp
    (value.trans_lt before)).trans (lt_min_iff.mp good).1

theorem inverse_diff (large : reference 0 < coord) :
    HasDerivAt (poleHeight reference pole) (poleHeight reference pole coord + coord ^ 2 / 2)⁻¹ coord := by
  obtain ⟨inside, eq⟩ := model.inverse_spec large
  have change := model.diff (Ioo_subset_Ico_self inside)
  rw [eq] at change
  exact HasDerivAt.of_local_left_inverse (model.inverse_cont large) change
    (add_pos_of_pos_of_nonneg inside.1 (by positivity)).ne'
    ((eventually_gt_nhds large).mono fun _ valid => (model.inverse_spec valid).2)

theorem tail (inside : level ∈ Ico 0 pole) (positive : 0 < reference level) :
    pole - level ≤ 2 / reference level := by
  by_contra! late
  obtain ⟨stop, long, short⟩ := exists_between (show level + 2 / reference level < pole by linarith)
  have order : level ≤ stop := (lt_add_of_pos_right level (by positivity : 0 < 2 / reference level)).le.trans long.le
  have sub : Icc level stop ⊆ Ico 0 pole := fun _ mem => ⟨inside.1.trans mem.1, mem.2.trans_lt short⟩
  have pos (time : ℝ) (mem : time ∈ Icc level stop) : 0 < reference time :=
    positive.trans_le (model.increasing.monotoneOn inside (sub mem) mem.1)
  have change := fun time mem => (model.diff (sub mem)).fun_inv (pos time mem).ne'
  have rate (time : ℝ) (mem : time ∈ Icc level stop) : deriv (fun point => (reference point)⁻¹) time ≤ -1 / 2 := by
    rw [(change time mem).deriv, div_le_iff₀ (pow_pos (pos time mem) 2)]
    linarith only [(sub mem).1]
  have estimate := (convex_Icc level stop).image_sub_le_mul_sub_of_deriv_le (HasDerivAt.continuousOn change)
    (fun _ mem => (change _ (interior_subset mem)).differentiableAt.differentiableWithinAt)
    (fun time mem => rate time (interior_subset mem)) level (left_mem_Icc.mpr order)
    stop (right_mem_Icc.mpr order) order
  rw [div_eq_mul_inv] at long
  linarith only [estimate, long, inv_pos.mpr (pos stop (right_mem_Icc.mpr order))]

theorem inverse_tail (large : reference 0 < coord) (pos : 0 < coord) :
    |poleHeight reference pole coord - pole| ≤ 2 / coord := by
  obtain ⟨inside, eq⟩ := model.inverse_spec large
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr inside.2)]
  simpa only [eq] using model.tail (Ioo_subset_Ico_self inside) (pos.trans_eq eq.symm)

end RegularPole
end LongestPeriod.Passage
