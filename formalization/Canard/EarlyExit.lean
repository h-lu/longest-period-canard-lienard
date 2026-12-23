module

public import Canard.AiryGap

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper depth : ℝ}
  {Index : Type*} {along : Filter Index} {deltas biases : Index → ℝ}

theorem early_exit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 < depth) (small : Tendsto deltas along (𝓝[>] 0))
    (tiny : Tendsto biases along (𝓝 0)) :
    ∃ radius > 0, ∃ limit ∈ Ioo 0 Airy.airyPole, ∀ cut ∈ Ioc 0 radius,
      ∀ᶠ idx in along, ∀ path : ℝ → ℝ,
        EquationOn fast slow fold (inner (deltas idx) (biases idx)) path (Icc (-depth) limit) →
        0 ≤ path (-depth) → (∀ time ∈ Icc 0 limit, |path time| ≤ cut / deltas idx) →
        ∃ time ∈ Icc 0 limit, cut / deltas idx ≤ path time := by
  obtain ⟨initial, above, away⟩ := airy_gap shape control units pos
  obtain ⟨basis⟩ := Airy.basis_exists
  have decrease : StrictAnti basis.exitMap := strictAnti_of_deriv_neg basis.exit_deriv_neg
  have gap := (decrease above).trans_eq basis.exit_at_attractor
  obtain ⟨limit, early, before⟩ := exists_between gap
  have positive := (basis.exit_positive initial).trans early
  obtain ⟨radius, room, exits⟩ := departures (along := along) shape control units
  refine ⟨radius, room, limit, ⟨positive, before⟩, ?_⟩
  intro cut size
  have large : Tendsto (fun idx => cut / deltas idx) along atTop := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using small.inv_tendsto_nhdsGT_zero.const_mul_atTop size.1
  have width := tendsto_nhdsWithin_iff.mp small
  have fits : ∀ᶠ idx in along, deltas idx * (cut / deltas idx) ≤ radius := by
    filter_upwards [width.2] with idx good
    rw [mul_div_cancel₀ _ (show 0 < deltas idx from good).ne']
    exact size.2
  obtain ⟨stops, paths, family⟩ := exits deltas biases _ (fun _ => initial) initial width.2 width.1 tiny large fits
    tendsto_const_nhds
  have converges := family.stop_limit shape control units (trajectory_pole basis initial)
    (by rw [basis.trajectory_initial]; exact tendsto_const_nhds)
  filter_upwards [family.boxes, family.solutions, converges.eventually_lt_const early,
    (width.1.prodMk_nhds tiny).eventually away] with idx box exit lt gap path eq start stays
  have here : Icc 0 (stops idx) ⊆ Icc 0 limit := Icc_subset_Icc le_rfl lt.le
  have past : Icc (-depth) 0 ⊆ Icc (-depth) limit := Icc_subset_Icc le_rfl positive.le
  have future : Icc 0 (stops idx) ⊆ Icc (-depth) limit := Icc_subset_Icc (neg_nonpos.mpr pos.le) lt.le
  have left := gap path (fun time mem => eq time (past mem)) start
  have order := (box.regular shape control (stops idx)).compare exit.pos.le exit.equation
    (right := path) (fun time mem => eq time (future mem)) (exit.first.trans_le left.le)
    (fun _ mem => abs_le.mp (exit.bounded mem)) (fun time mem => abs_le.mp (stays time (here mem)))
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact ⟨_, ⟨exit.pos.le, lt.le⟩, exit.last.symm.trans_le (order _ (right_mem_Icc.mpr exit.pos.le))⟩

end LongestPeriod.Competitor
