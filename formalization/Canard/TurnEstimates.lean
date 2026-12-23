module

public import Canard.HeightBarrier

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

structure Estimates (fast : ℝ → ℝ) (fold height center peak west east error : ℝ) (path : ℝ → Plane) : Prop where
  left : abscissa path west < 0
  right : 0 < abscissa path east
  base : altitude path 0 ∈ Ico (-error) 0
  centerBound : fast (max center 0) < error
  top : altitude path peak ≤ height + error
  upperHeight : altitude path peak ≤ max (fast center) (fast (abscissa path east)) + error
  upperWest : fold ≤ abscissa path west → altitude path peak ≤ fast (abscissa path west) + 2 * error
  highWest : abscissa path west < fold → height < altitude path peak

variable {fast slow : ℝ → ℝ} {eps bias center fold height lower upper size low high duration peak west east : ℝ}
  {path : ℝ → Plane}

theorem anchor_inside (control : H2 slow fold lower upper) : equilibrium slow lower ∈ Ioo fold 0 := by
  have mem := left_mem_Icc.mpr (control.lowerNeg.trans control.upperPos).le
  have eq := control.equilibrium_at mem
  exact ⟨(control.center_properties mem eq).1,
    control.root_strictMono (eq.symm ▸ mem) (eq.trans_lt (control.lowerNeg.trans_eq control.zero.symm))⟩

theorem peak_margin (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    fast (equilibrium slow lower) < height := by
  have here := anchor_inside control
  exact (shape.mid_anti (left_mem_Icc.mpr shape.negative.le) (Ioo_subset_Icc_self here) here.1).trans_eq shape.top

namespace Turns
variable (turns : Turns fast slow eps bias center duration peak west east path)
  (cage : Cage fast slow eps bias center size low high path) (shape : H1 fast fold height)
  (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper)
include turns cage shape control member

theorem east_positive (small : overshoot size high eps < height - fast (equilibrium slow lower)) :
    0 < abscissa path east := by
  by_contra! nonpos
  have after := (control.center_range member turns.root).1
  have bound := turns.upper_right cage (level := fast (equilibrium slow lower)) (by
    intro pos mem
    have here := anchor_inside control
    have move := after.trans mem.1
    exact shape.mid_anti.antitoneOn (Ioo_subset_Icc_self here) ⟨here.1.le.trans move, mem.2.trans nonpos⟩ move)
  linarith [(turns.reaches_fold control member shape nonpos).2]

theorem estimates (small : overshoot size high eps < height - fast (equilibrium slow lower)) :
    Estimates fast fold height center peak west east (overshoot size high eps) path := by
  have after := (control.center_properties member turns.root).1
  have left := turns.negative_west control member shape
  have right := turns.east_positive cage shape control member small
  have negative := turns.negative_bottom control member shape right
  have pos : 0 < overshoot size high eps := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) cage.cost_pos
  have bottom := turns.lower_right cage (level := 0) fun point here => shape.after_fold (after.le.trans here.1)
  have central : fast (max center 0) < overshoot size high eps := by
    rcases le_total center 0 with before | beyond
    · rwa [max_eq_right before, shape.bottom]
    rw [max_eq_left beyond]
    have high := turns.lower_right cage (level := fast center) fun point here =>
      shape.right_mono.monotoneOn beyond (beyond.trans here.1) here.1
    linarith
  have lowPosition (point : ℝ) (nonneg : 0 ≤ point) (le : point ≤ center) : fast point ≤ overshoot size high eps :=
    (shape.right_mono.monotoneOn nonneg (le_max_right center 0) (le.trans (le_max_left _ _))).trans central.le
  refine ⟨left, right, ⟨by simpa using bottom, negative⟩, central, ?_, ?_, ?_, ?_⟩
  · apply turns.upper_left cage
    intro point here
    rcases le_total point 0 with nonpos | nonneg
    · exact shape.before_origin nonpos
    exact (lowPosition _ nonneg here.2).trans (small.le.trans
      (sub_le_self _ (shape.after_fold (anchor_inside control).1.le)))
  · apply turns.upper_right cage
    intro point here
    rcases le_total point 0 with nonpos | nonneg
    · exact le_max_of_le_left (shape.mid_anti.antitoneOn ⟨after.le, here.1.trans nonpos⟩
        ⟨after.le.trans here.1, nonpos⟩ here.1)
    exact le_max_of_le_right (shape.right_mono.monotoneOn nonneg right.le here.2)
  · intro inside
    have upperBound := turns.upper_left cage (level := fast (abscissa path west) + overshoot size high eps) (by
      intro point here
      rcases le_total point 0 with nonpos | nonneg
      · exact (shape.mid_anti.antitoneOn ⟨inside, left.le⟩ ⟨inside.trans here.1, nonpos⟩ here.1).trans
          (le_add_of_nonneg_right pos.le)
      exact (lowPosition _ nonneg here.2).trans (le_add_of_nonneg_left (shape.after_fold inside)))
    linarith
  intro outside
  obtain ⟨point, _, _, above⟩ := turns.upper_pass ⟨outside, after.trans turns.last⟩
  exact shape.top.symm.trans_lt (above.trans_le (turns.levels point).2)

end Turns

theorem uniform_estimates (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ size > 0, ∃ low > 0, ∃ high > 0, ∀ᶠ eps in 𝓝[>] 0, ∀ bias ∈ Icc lower upper, ∀ center duration peak west east path,
      Turns fast slow eps bias center duration peak west east path →
      Cage fast slow eps bias center size low high path ∧
      Estimates fast fold height center peak west east (overshoot size high eps) path := by
  obtain ⟨size, large, low, pos, high, big, all⟩ := uniform_cage shape control
  refine ⟨size, large, low, pos, high, big, ?_⟩
  filter_upwards [all, (overshoot_limit size high).eventually_lt_const (sub_pos.mpr (peak_margin shape control))]
    with eps bound small
  intro bias member center duration peak west east path turns
  have cage := bound bias member _ _ _ _ _ _ turns
  exact ⟨cage, turns.estimates cage shape control member small⟩

end LongestPeriod.Competitor
