module

public import Canard.PoleInverse
public import Canard.ExitHead

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

structure PoleSection (reference : ℝ → ℝ) (pole cut : ℝ) : Prop where
  model : RegularPole reference pole
  inside : cut ∈ Ioo 0 pole
  high : 1 ≤ reference cut

variable {fast slow reference path : ℝ → ℝ} {fold height lower upper pole cut coord : ℝ}
  {Index : Type*} {along : Filter Index} {deltas biases bounds initials stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem RegularPole.section_exists (model : RegularPole reference pole) : ∃ cut, PoleSection reference pole cut := by
  obtain ⟨cut, inside, high⟩ := model.high (max 1 (reference 0))
  obtain ⟨large, above⟩ := max_lt_iff.mp high
  have pos := inside.1.lt_of_ne (fun eq => above.ne (congrArg reference eq))
  exact ⟨cut, model, ⟨pos, inside.2⟩, large.le⟩

namespace PoleSection
variable (point : PoleSection reference pole cut)
include point

theorem above : reference 0 < reference cut := point.model.increasing (left_mem_Ico.mpr point.model.positive)
  (Ioo_subset_Ico_self point.inside) point.inside.1

theorem read : poleHeight reference pole (reference cut) = cut := point.model.cancel (Ioo_subset_Ico_self point.inside)

theorem remainder (large : reference cut ≤ coord) : |poleHeight reference pole coord - pole| ≤ 2 / coord :=
  point.model.inverse_tail (point.above.trans_le large) (zero_lt_one.trans_le (point.high.trans large))

theorem hit (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (near : (fun idx => initials idx - reference 0) =O[along] deltas)
    (thin : ∀ᶠ idx in along, |biases idx| ≤ deltas idx) :
    ∃ (hits : Index → ℝ) (size : ℝ), (fun idx => hits idx - cut) =O[along] deltas ∧
      ∀ᶠ idx in along, hits idx ∈ Ioo 0 (stops idx) ∧ paths idx (hits idx) = reference cut ∧
        ∀ time ∈ Icc 0 (hits idx), |paths idx time| ≤ size := by
  obtain ⟨size, solve, center, smooth, hits⟩ := Head.from_pole shape control units point.model point.inside
  let args := fun idx => (deltas idx, initials idx, biases idx)
  let origin : ExitInput := (0, reference 0, 0)
  have small : biases =O[along] deltas := IsBigO.of_bound' (thin.mono fun idx mem => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact mem.trans (le_abs_self _))
  have data : (fun idx => args idx - origin) =O[along] deltas := by
    exact ((isBigO_refl deltas along).prod_left (near.prod_left small)).congr
      (fun idx => by simp [args, origin, Prod.mk_sub_mk]) (fun _ => rfl)
  have close : Tendsto args along (𝓝 origin) := by
    have initial := (near.trans_tendsto family.small).add_const (reference 0)
    simp only [sub_add_cancel, zero_add] at initial
    exact family.small.prodMk_nhds (initial.prodMk_nhds family.biasSmall)
  have diff := (smooth.fst.differentiableAt (by simp)).isBigO_sub.comp_tendsto close
  refine ⟨fun idx => (solve (args idx)).1, size, ?_, ?_⟩
  · simpa only [Function.comp_def, center] using diff.trans data
  filter_upwards [close.eventually hits, family.large.eventually_gt_atTop size, family.solutions, family.boxes]
    with idx hit big arc box
  obtain ⟨curve, first, final, equation, bounded, _⟩ := Head.read_hit hit control
  obtain ⟨before, same⟩ := arc.matches box shape control hit.positive.le equation
    (fun _ mem => (bounded _ mem).trans_lt big) first
  exact ⟨⟨hit.positive, before⟩, (same (right_mem_Icc.mpr hit.positive.le)).trans final,
    fun _ mem => (congrArg abs (same mem)).trans_le (bounded _ mem)⟩

end PoleSection
end LongestPeriod.Passage
