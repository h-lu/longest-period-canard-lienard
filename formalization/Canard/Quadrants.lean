module

public import Canard.SingleTurn

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor.Turns

variable {fast slow : ℝ → ℝ} {eps bias center duration peak west east time pos : ℝ}
  {path : ℝ → Plane} (turns : Turns fast slow eps bias center duration peak west east path)
include turns

theorem first : abscissa path west < center := turns.left _ turns.outward.inside

theorem last : center < abscissa path east := turns.right _ turns.inward.inside

theorem ordered : west < east := turns.outward.inside.2.trans turns.inward.inside.1

theorem west_level : altitude path west = fast (abscissa path west) := sub_eq_zero.mp turns.outward.hit

theorem east_level : altitude path east = fast (abscissa path east) := sub_eq_zero.mp (neg_eq_zero.mp turns.inward.hit)

theorem eastward (mem : time ∈ Ioo west east) : 0 < velocity fast path time := by
  rcases le_or_gt time peak with early | late
  · exact turns.outward.after time ⟨mem.1, early⟩
  exact neg_neg_iff_pos.mp (turns.inward.before time ⟨late.le, mem.2⟩)

theorem final_leg (mem : time ∈ Ioc east duration) : velocity fast path time < 0 :=
  neg_pos.mp (turns.inward.after time mem)

theorem departing : StrictAntiOn (abscissa path) (Icc 0 west) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) turns.sol.continuous.fst.continuousOn
  rw [interior_Icc]
  intro time inside
  rw [(turns.sol.horizontal time).deriv]
  exact turns.outward.before _ (Ioo_subset_Ico_self inside)

theorem advancing : StrictMonoOn (abscissa path) (Icc west east) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) turns.sol.continuous.fst.continuousOn
  rw [interior_Icc]
  intro time inside
  rw [(turns.sol.horizontal time).deriv]
  exact turns.eastward inside

theorem returning : StrictAntiOn (abscissa path) (Icc east duration) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) turns.sol.continuous.fst.continuousOn
  rw [interior_Icc]
  intro time inside
  rw [(turns.sol.horizontal time).deriv]
  exact turns.final_leg (Ioo_subset_Ioc_self inside)

theorem positions (time : ℝ) : abscissa path time ∈ Icc (abscissa path west) (abscissa path east) := by
  obtain ⟨point, mem, eq⟩ := (show path time ∈ path '' Icc 0 duration from turns.image.symm ▸ mem_range_self time)
  rw [show abscissa path time = abscissa path point from congrArg Prod.fst eq.symm]
  rcases le_total point west with early | after
  · have here : point ∈ Icc 0 west := ⟨mem.1, early⟩
    exact ⟨turns.departing.antitoneOn here (right_mem_Icc.mpr turns.outward.inside.1.le) early,
      (turns.departing.antitoneOn (left_mem_Icc.mpr turns.outward.inside.1.le) here mem.1).trans
        (turns.base.trans_le turns.last.le)⟩
  rcases le_total point east with middle | late
  · have here : point ∈ Icc west east := ⟨after, middle⟩
    exact ⟨turns.advancing.monotoneOn (left_mem_Icc.mpr turns.ordered.le) here after,
      turns.advancing.monotoneOn here (right_mem_Icc.mpr turns.ordered.le) middle⟩
  have here : point ∈ Icc east duration := ⟨late, mem.2⟩
  exact ⟨(turns.first.le.trans_eq turns.finish.symm).trans
    (turns.returning.antitoneOn here (right_mem_Icc.mpr turns.inward.inside.2.le) mem.2),
    turns.returning.antitoneOn (left_mem_Icc.mpr turns.inward.inside.2.le) here late⟩

theorem upper_pass (inside : pos ∈ Ioo (abscissa path west) (abscissa path east)) :
    ∃ point ∈ Ioo west east, abscissa path point = pos ∧ fast pos < altitude path point := by
  obtain ⟨point, mem, hit⟩ := intermediate_value_Icc turns.ordered.le
    (show Continuous (abscissa path) from turns.sol.continuous.fst).continuousOn (Ioo_subset_Icc_self inside)
  have mid : point ∈ Ioo west east :=
    ⟨mem.1.lt_of_ne (fun eq => inside.1.ne ((congrArg (abscissa path) eq).trans hit)),
      mem.2.lt_of_ne (fun eq => inside.2.ne' ((congrArg (abscissa path) eq).symm.trans hit))⟩
  exact ⟨point, mid, hit, hit ▸ (sub_pos.mp (turns.eastward mid) : fast (abscissa path point) < altitude path point)⟩

theorem lower_pass (inside : pos ∈ Ioo (abscissa path west) (abscissa path east)) :
    ∃ point ∈ Ico 0 west ∪ Ioc east duration, abscissa path point = pos ∧ altitude path point < fast pos := by
  have cont : Continuous (abscissa path) := turns.sol.continuous.fst
  rcases le_or_gt pos center with early | late
  · obtain ⟨point, mem, hit⟩ := intermediate_value_Icc' turns.outward.inside.1.le cont.continuousOn
      ⟨inside.1.le, early.trans_eq turns.base.symm⟩
    have mid : point ∈ Ico 0 west := ⟨mem.1,
      mem.2.lt_of_ne (fun eq => inside.1.ne ((congrArg (abscissa path) eq).symm.trans hit))⟩
    exact ⟨point, Or.inl mid, hit, hit ▸ (sub_neg.mp (turns.outward.before _ mid) : altitude path point < fast (abscissa path point))⟩
  obtain ⟨point, mem, hit⟩ := intermediate_value_Icc' turns.inward.inside.2.le cont.continuousOn
    ⟨turns.finish.trans_le late.le, inside.2.le⟩
  have mid : point ∈ Ioc east duration := ⟨mem.1.lt_of_ne
    (fun eq => inside.2.ne' ((congrArg (abscissa path) eq).trans hit)), mem.2⟩
  exact ⟨point, Or.inr mid, hit, hit ▸ (sub_neg.mp (turns.final_leg mid) : altitude path point < fast (abscissa path point))⟩

theorem lower_left {level : ℝ} (side : pos < center) (below : level < fast pos) (mem : (pos, level) ∈ range path) :
    ∃ point ∈ Ioo 0 west, path point = (pos, level) := by
  rw [← turns.image] at mem
  obtain ⟨point, bounds, hit⟩ := mem
  have coord : abscissa path point = pos := congrArg Prod.fst hit
  have low : velocity fast path point < 0 := by rw [velocity, hit]; exact sub_neg.mpr below
  have after := bounds.1.lt_of_ne (fun eq => side.ne (coord.symm.trans ((congrArg (abscissa path) eq.symm).trans turns.base)))
  refine ⟨point, ⟨after, ?_⟩, hit⟩
  by_contra! late
  have later := late.lt_of_ne fun eq => low.ne ((congrArg (velocity fast path) eq.symm).trans turns.outward.hit)
  rcases lt_or_ge point east with before | beyond
  · exact low.not_ge (turns.eastward ⟨later, before⟩).le
  exact side.not_ge (turns.finish.symm.trans_le ((turns.returning.antitoneOn ⟨beyond, bounds.2⟩
    (right_mem_Icc.mpr turns.inward.inside.2.le) bounds.2).trans_eq coord))

end LongestPeriod.Competitor.Turns
