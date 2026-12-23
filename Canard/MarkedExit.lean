module

public import Canard.ExitEnvelope

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

structure MarkedExit (fast slow reference : ℝ → ℝ) (fold radius pole cut delta bias initial stop hit size budget : ℝ)
    (path : ℝ → ℝ) : Prop where
  sectionAt : PoleSection reference pole cut
  positive : 0 < radius
  width : 0 < delta
  small : |bias| ≤ delta
  box : ExitBox fast slow fold delta bias (radius / delta)
  arc : Departure fast slow fold delta bias (radius / delta) initial stop path
  short : stop ≤ pole + 1
  inside : hit ∈ Ioo 0 stop
  value : path hit = reference cut
  near : |hit - cut| ≤ budget * delta
  headBound : ∀ time ∈ Icc 0 hit, |path time| ≤ size

variable {fast slow reference path : ℝ → ℝ} {fold height lower upper radius pole cut delta bias initial stop hit size budget level : ℝ}
  {Index : Type*} {along : Filter Index} {deltas biases initials stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem ExitFamily.marking (family : ExitFamily along fast slow fold deltas biases
    (fun idx => radius / deltas idx) initials stops paths) (positive : 0 < radius)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (model : RegularPole reference pole) (near : (fun idx => initials idx - reference 0) =O[along] deltas)
    (thin : ∀ᶠ idx in along, |biases idx| ≤ deltas idx) :
    ∃ cut, PoleSection reference pole cut ∧ ∃ size ≥ 0, ∃ budget ≥ 0, ∀ᶠ idx in along, ∃ hit,
      MarkedExit fast slow reference fold radius pole cut (deltas idx) (biases idx) (initials idx) (stops idx)
        hit size budget (paths idx) := by
  obtain ⟨cut, point⟩ := model.section_exists
  obtain ⟨hits, size, close, valid⟩ := point.hit shape control units family near thin
  obtain ⟨budget, pos, estimate⟩ := isBigO_iff'.mp close
  have begins := (near.trans_tendsto family.small).add_const (reference 0)
  simp only [sub_add_cancel, zero_add] at begins
  have limit := family.stop_limit shape control units model begins
  refine ⟨cut, point, |size|, abs_nonneg _, budget, pos.le, ?_⟩
  filter_upwards [family.positive, thin, family.solutions, family.boxes, limit.eventually_le_const (lt_add_one _),
    valid, estimate] with idx width small arc box short mark approx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos width] at approx
  exact ⟨hits idx, point, positive, width, small, box, arc, short, mark.1, mark.2.1, approx,
    fun _ mem => (mark.2.2 _ mem).trans (le_abs_self _)⟩

namespace MarkedExit
variable (data : MarkedExit fast slow reference fold radius pole cut delta bias initial stop hit size budget path)
include data

theorem tail_sub : Icc hit stop ⊆ Icc 0 stop := Icc_subset_Icc_left data.inside.1.le

theorem offset (mem : level ∈ Icc 0 stop) : |delta * path level| ≤ radius := by
  rw [abs_mul, abs_of_pos data.width]
  exact (le_div_iff₀' data.width).mp (data.arc.bounded mem)

theorem mark (mem : level ∈ Icc hit stop) : reference cut ≤ path level :=
  data.value.symm.trans_le (data.arc.rising.monotoneOn (Ioo_subset_Icc_self data.inside) (data.tail_sub mem) mem.1)

theorem point (mem : level ∈ Icc hit stop) : ExitPoint slow fold radius delta bias (pole + 1) level (path level) :=
  ⟨data.width, data.small, data.offset (data.tail_sub mem), data.sectionAt.high.trans (data.mark mem),
    ⟨(data.tail_sub mem).1, mem.2.trans data.short⟩, (data.box.drift _ (data.arc.bounded (data.tail_sub mem))).1⟩

theorem target (mem : level ∈ Icc hit stop) : poleHeight reference pole (path level) ∈ Icc 0 (pole + 1) :=
  Icc_subset_Icc_right (lt_add_one pole).le (Ioo_subset_Icc_self
    (data.sectionAt.model.inverse_spec (data.sectionAt.above.trans_le (data.mark mem))).1)

theorem log_diff (mem : level ∈ Icc hit stop) : HasDerivAt (fun time => Real.log (path time))
    (slope fast slow fold (inner delta bias) level (path level) / path level) level :=
  (data.arc.equation _ (data.tail_sub mem)).log (data.point mem).coord_pos.ne'

theorem offset_diff (mem : level ∈ Icc hit stop) :
    HasDerivAt (fun time => heightOffset fast slow fold delta time (path time) (poleHeight reference pole (path time)))
      (heightRate fast slow fold delta bias level (path level) (poleHeight reference pole (path level))) level := by
  have change := (data.sectionAt.model.inverse_diff (data.sectionAt.above.trans_le (data.mark mem))).comp level
    (data.arc.equation _ (data.tail_sub mem))
  exact ((hasDerivAt_id' level).fun_sub change).fun_sub ((data.log_diff mem).const_mul _)

end MarkedExit
end LongestPeriod.Passage
