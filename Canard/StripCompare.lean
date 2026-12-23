module

public import Canard.BiasStrip

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

theorem outward_barrier {path rate : ℝ → ℝ} {start stop center bound : ℝ} (inside : center ∈ Icc start stop)
    (diff : ∀ time ∈ Icc start stop, HasDerivAt path (rate time) time)
    (initial : path center ≤ bound)
    (before : ∀ time ∈ Icc start center, bound < path time → 0 < rate time)
    (after : ∀ time ∈ Icc center stop, bound < path time → rate time < 0) :
    ∀ time ∈ Icc start stop, path time ≤ bound := by
  intro time mem
  rcases le_total time center with early | late
  · exact backwards_barrier inside.1 (fun _ here => diff _ (Icc_subset_Icc_right inside.2 here))
      initial before time ⟨mem.1, early⟩
  have reverse (point : ℝ) (here : point ∈ Icc (-stop) (-center)) : -point ∈ Icc center stop :=
    ⟨by linarith [here.2], by linarith [here.1]⟩
  have reg (point : ℝ) (here : point ∈ Icc (-stop) (-center)) : HasDerivAt (fun arg => path (-arg))
      (-(rate (-point))) point := by
    apply ((diff _ (Icc_subset_Icc_left inside.1 (reverse _ here))).comp point (hasDerivAt_id' point).neg).congr_deriv
    ring
  simpa only [neg_neg] using backwards_barrier (neg_le_neg inside.2) reg (bound := bound)
    (by simpa only [neg_neg]) (fun _ here high => neg_pos.mpr (after _ (reverse _ here) high))
    (-time) ⟨neg_le_neg mem.2, neg_le_neg late⟩

namespace StripData
variable {fast slow path other : ℝ → ℝ} {fold height lower upper eta delta bias target base cap level : ℝ}
  (strip : StripData fast slow fold eta delta bias cap) (arc : Crossing fast slow fold delta bias cap base path)
  (second : StripData fast slow fold eta delta target cap) (next : Crossing fast slow fold delta target cap base other)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include strip arc second next shape control

theorem potential_ceiling (mem : level ∈ Icc (-cap) 0) :
    onPath slow fold delta bias path level - onPath slow fold delta target other level ≤ -fold * |bias - target| := by
  let gap := fun arg => onPath slow fold delta bias path arg - onPath slow fold delta target other arg
  let bound := -fold * |bias - target|
  have center : -base ∈ Icc (-cap) 0 := ⟨neg_le_neg arc.whereAt.2, neg_nonpos.mpr arc.whereAt.1⟩
  have diff (arg : ℝ) (here : arg ∈ Icc (-cap) 0) : HasDerivAt gap
      ((fast (lateral fold delta other arg) - fast (lateral fold delta path arg)) / delta) arg := by
    apply ((strip.potential_rate arc shape control here).sub (second.potential_rate next shape control here)).congr_deriv
    ring
  have initial : gap (-base) ≤ bound := by
    simp only [gap, onPath, lateral, arc.initial, next.initial, mul_zero, add_zero, potential, sub_self, zero_sub]
    exact mul_nonneg (neg_nonneg.mpr shape.negative.le) (abs_nonneg _)
  have compare (arg : ℝ) (here : arg ∈ Icc (-cap) 0) (high : bound < gap arg) :
      lateral fold delta other arg < lateral fold delta path arg := by
    by_contra! le
    have low := second.potential_lower next control arc here le
    rw [abs_sub_comm target] at low
    unfold gap bound at high
    linarith
  refine outward_barrier center diff initial ?_ ?_ level mem
  · intro arg here high
    exact div_pos (sub_pos.mpr (shape.mid_anti (second.middle_side next here) (strip.middle_side arc here)
      (compare _ (Icc_subset_Icc_right center.2 here) high))) strip.pos
  · intro arg here high
    exact div_neg_of_neg_of_pos (sub_neg.mpr (shape.left_mono (second.left_side next here) (strip.left_side arc here)
      (compare _ (Icc_subset_Icc_left center.1 here) high))) strip.pos

theorem lateral_change (mem : level ∈ Icc (-cap) 0) :
    |lateral fold delta path level - lateral fold delta other level| ≤ 4 * (-fold) * |bias - target| := by
  rcases le_total (lateral fold delta other level) (lateral fold delta path level) with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    linarith only [strip.potential_lower arc control next mem le,
      strip.potential_ceiling arc second next shape control mem]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le), abs_sub_comm bias]
    linarith only [second.potential_lower next control arc mem le,
      second.potential_ceiling next strip arc shape control mem]

theorem sample_change (mem : level ∈ Icc (-cap) 0) :
    dist (sample fold height delta bias path level) (sample fold height delta target other level) ≤
      (1 + 4 * (-fold)) * |bias - target| := by
  have bound := strip.lateral_change arc second next shape control mem
  unfold lateral at bound
  simp only [sample, Prod.dist_eq, dist_self, Real.dist_eq, max_le_iff]
  have pos := mul_nonneg (neg_nonneg.mpr shape.negative.le) (abs_nonneg (bias - target))
  constructor
  · constructor <;> linarith [abs_nonneg (bias - target)]
  · linarith [abs_nonneg (bias - target)]

end StripData
end LongestPeriod.Passage
