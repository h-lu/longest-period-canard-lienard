module

public import Canard.AxisSection

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

structure Oval (fast slow : ℝ → ℝ) (eps bias center duration peak : ℝ) (path : ℝ → Plane) : Prop where
  positive : 0 < eps
  root : slow center = bias
  sol : Solves (field fast slow eps bias) path
  least : IsLeast (periods path) duration
  inside : peak ∈ Ioo 0 duration
  base : abscissa path 0 = center
  crown : abscissa path peak = center
  below : altitude path 0 < fast center
  above : fast center < altitude path peak
  left : ∀ time ∈ Ioo 0 peak, abscissa path time < center
  right : ∀ time ∈ Ioo peak duration, center < abscissa path time
  rises : StrictMonoOn (altitude path) (Icc 0 peak)
  falls : StrictAntiOn (altitude path) (Icc peak duration)

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias center duration peak : ℝ}
  {trace : Set Plane} {path : ℝ → Plane}

theorem oval_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < eps)
    (member : bias ∈ Icc lower upper) (root : slow center = bias) (cycle : Cycle (field fast slow eps bias) trace duration) :
    ∃ path peak, range path = trace ∧ Oval fast slow eps bias center duration peak path := by
  obtain ⟨point, mem, first, low, best⟩ := highest_bottom shape control positive member root cycle
  obtain ⟨curve, sol, image, initial, least⟩ := cycle.through mem
  have complete : curve duration = curve 0 := by simpa using least.1.2 0
  have rule := axes shape control positive member root cycle sol image
  have simple : SimpleTrace (displacement center curve) (elevation fast center curve) duration := by
    intro early one late two same equal
    apply sol.injOn_period ((smooth_field shape.smooth control.smooth eps bias).of_le (by simp)) least one two
    exact Prod.ext (sub_left_inj.mp same) (sub_left_inj.mp equal)
  have begin : displacement center curve 0 = 0 := sub_eq_zero.mpr ((congrArg Prod.fst initial).trans first)
  have below : elevation fast center curve 0 < 0 := sub_neg.mpr ((congrArg Prod.snd initial).trans_lt low)
  have finish : displacement center curve duration = 0 := by simpa [displacement, abscissa, complete] using begin
  have same : elevation fast center curve duration = elevation fast center curve 0 := by
    simp [elevation, altitude, complete]
  have greatest : ∀ time ∈ Ioo 0 duration, displacement center curve time = 0 → elevation fast center curve time < 0 →
      elevation fast center curve time ≤ elevation fast center curve 0 := by
    intro time _ zero neg
    have le := best (curve time) (image ▸ mem_range_self time) (sub_eq_zero.mp zero) (sub_neg.mp neg)
    exact sub_le_sub (le.trans_eq (congrArg Prod.snd initial.symm)) le_rfl
  obtain ⟨top, inside, one, two⟩ := rule.single_swing simple least.1.1 begin finish same below greatest
  exact ⟨curve, top, image, positive, root, sol, least, inside, sub_eq_zero.mp begin, sub_eq_zero.mp one.last,
    sub_neg.mp below, sub_pos.mp (rule.ends one).2, fun time valid => sub_neg.mp (one.side time valid),
    fun time valid => sub_pos.mp (neg_neg_iff_pos.mp (two.side time valid)),
    fun _ early _ late lt => (sub_lt_sub_iff_right (fast center)).mp (one.rises early late lt),
    fun _ early _ late lt => (sub_lt_sub_iff_right (fast center)).mp (neg_lt_neg_iff.mp (two.rises early late lt))⟩

namespace Oval
variable (oval : Oval fast slow eps bias center duration peak path)
include oval

theorem closed : path duration = path 0 := by simpa using oval.least.1.2 0

theorem image : path '' Icc 0 duration = range path := by
  simpa using oval.least.1.2.image_Icc oval.least.1.1 0

theorem finish : abscissa path duration = center := (congrArg Prod.fst oval.closed).trans oval.base

theorem bottom : altitude path duration = altitude path 0 := congrArg Prod.snd oval.closed

theorem levels (time : ℝ) : altitude path time ∈ Icc (altitude path 0) (altitude path peak) := by
  obtain ⟨point, mem, eq⟩ := (show path time ∈ path '' Icc 0 duration from oval.image.symm ▸ mem_range_self time)
  rw [show altitude path time = altitude path point from congrArg Prod.snd eq.symm]
  rcases le_total point peak with early | late
  · have here : point ∈ Icc 0 peak := ⟨mem.1, early⟩
    exact ⟨oval.rises.monotoneOn (left_mem_Icc.mpr oval.inside.1.le) here mem.1,
      oval.rises.monotoneOn here (right_mem_Icc.mpr oval.inside.1.le) early⟩
  have here : point ∈ Icc peak duration := ⟨late, mem.2⟩
  exact ⟨oval.bottom.symm.trans_le (oval.falls.antitoneOn here (right_mem_Icc.mpr oval.inside.2.le) mem.2),
    oval.falls.antitoneOn (left_mem_Icc.mpr oval.inside.2.le) here late⟩

end Oval
end LongestPeriod.Competitor
