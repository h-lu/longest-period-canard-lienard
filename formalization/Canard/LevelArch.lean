module

public import Canard.Geometry
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

structure Arch (horizontal vertical : ℝ → ℝ) (start stop : ℝ) : Prop where
  order : start < stop
  first : horizontal start = 0
  last : horizontal stop = 0
  side : ∀ time ∈ Ioo start stop, horizontal time < 0
  west : Continuous horizontal
  level : Continuous vertical
  rises : StrictMonoOn vertical (Icc start stop)

def timeAt (vertical : ℝ → ℝ) (start stop : ℝ) := Function.invFunOn vertical (Icc start stop)

variable {horizontal vertical : ℝ → ℝ} {start stop next finish value time : ℝ}

namespace Arch
variable (arc : Arch horizontal vertical start stop)
include arc

theorem ordered : vertical start < vertical stop :=
  arc.rises (left_mem_Icc.mpr arc.order.le) (right_mem_Icc.mpr arc.order.le) arc.order

theorem reading (inside : value ∈ Icc (vertical start) (vertical stop)) :
    timeAt vertical start stop value ∈ Icc start stop ∧ vertical (timeAt vertical start stop value) = value :=
  Function.invFunOn_pos (intermediate_value_Icc arc.order.le arc.level.continuousOn inside)

theorem regular : ContinuousOn (timeAt vertical start stop) (Icc (vertical start) (vertical stop)) :=
  continuous_branch isCompact_Icc arc.level arc.rises.injOn (fun _ mem => (arc.reading mem).1)
    (fun _ mem => (arc.reading mem).2)

theorem direct (inside : time ∈ Icc start stop) : timeAt vertical start stop (vertical time) = time :=
  arc.rises.injOn.leftInvOn_invFunOn inside

theorem interior_time (inside : value ∈ Ioo (vertical start) (vertical stop)) :
    timeAt vertical start stop value ∈ Ioo start stop := by
  obtain ⟨mem, eq⟩ := arc.reading (Ioo_subset_Icc_self inside)
  exact ⟨(arc.rises.lt_iff_lt (left_mem_Icc.mpr arc.order.le) mem).mp (eq.symm ▸ inside.1),
    (arc.rises.lt_iff_lt mem (right_mem_Icc.mpr arc.order.le)).mp (eq.symm ▸ inside.2)⟩

theorem interlace (other : Arch horizontal vertical next finish)
    (low : vertical start < vertical next) (inside : vertical next < vertical stop)
    (high : vertical stop < vertical finish) :
    ∃ earlier ∈ Ioo start stop, ∃ later ∈ Ioo next finish,
      horizontal earlier = horizontal later ∧ vertical earlier = vertical later := by
  let difference := fun level => horizontal (timeAt vertical start stop level) - horizontal (timeAt vertical next finish level)
  have cont : ContinuousOn difference (Icc (vertical next) (vertical stop)) :=
    (arc.west.comp_continuousOn (arc.regular.mono (Icc_subset_Icc_left low.le))).sub
      (arc.west.comp_continuousOn (other.regular.mono (Icc_subset_Icc_right high.le)))
  have before : difference (vertical next) < 0 := by
    unfold difference
    rw [other.direct (left_mem_Icc.mpr other.order.le), other.first, sub_zero]
    exact arc.side _ (arc.interior_time ⟨low, inside⟩)
  have after : 0 < difference (vertical stop) := by
    unfold difference
    rw [arc.direct (right_mem_Icc.mpr arc.order.le), arc.last, zero_sub, neg_pos]
    exact other.side _ (other.interior_time ⟨inside, high⟩)
  obtain ⟨level, mem, same⟩ := intermediate_value_Icc inside.le cont ⟨before.le, after.le⟩
  have mid : level ∈ Ioo (vertical next) (vertical stop) :=
    ⟨mem.1.lt_of_ne fun eq => before.ne (eq.symm ▸ same), mem.2.lt_of_ne fun eq => after.ne' (eq ▸ same)⟩
  have one : level ∈ Ioo (vertical start) (vertical stop) := ⟨low.trans mid.1, mid.2⟩
  have two : level ∈ Ioo (vertical next) (vertical finish) := ⟨mid.1, mid.2.trans high⟩
  exact ⟨_, arc.interior_time one, _, other.interior_time two, sub_eq_zero.mp same,
    (arc.reading (Ioo_subset_Icc_self one)).2.trans (other.reading (Ioo_subset_Icc_self two)).2.symm⟩

end Arch
end LongestPeriod.Competitor
