module

public import Canard.ScalarBox

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

variable {flow : ℝ → ℝ → ℝ} {start stop low high : ℝ} {path : ℝ → ℝ}

theorem backward_interior (cont : ContinuousOn path (Icc start stop)) (safe : path stop ∈ Ioo low high)
    (improves : ∀ first ∈ Icc start stop, MapsTo path (Icc first stop) (Icc low high) →
      path first ∈ Ioo low high) : MapsTo path (Icc start stop) (Ioo low high) := by
  intro time inside
  by_contra outside
  have closed := cont.preimage_isClosed_of_isClosed isClosed_Icc (isOpen_Ioo (a := low) (b := high)).isClosed_compl
  have compact := isCompact_Icc.of_isClosed_subset closed inter_subset_left
  obtain ⟨first, ⟨mem, fails⟩, last⟩ := compact.exists_isMaxOn ⟨time, inside, outside⟩ continuousOn_id
  have ne : first ≠ stop := by rintro rfl; exact fails safe
  have rest : MapsTo path (Ioc first stop) (Icc low high) := by
    intro next good
    apply Ioo_subset_Icc_self
    by_contra bad
    exact good.1.not_ge (last (show next ∈ _ ∩ path ⁻¹' (Ioo low high)ᶜ from
      ⟨⟨mem.1.trans good.1.le, good.2⟩, bad⟩))
  have cont' : ContinuousOn path (closure (Ioc first stop)) := by
    rw [closure_Ioc ne]
    exact cont.mono (Icc_subset_Icc_left mem.1)
  have all := rest.closure_of_continuousOn cont'
  rw [closure_Ioc ne, isClosed_Icc.closure_eq] at all
  exact fails (improves first mem all)

theorem BoxRegular.backward_solution (regular : BoxRegular flow start stop low high) (order : start ≤ stop)
    (bounds : low ≤ high) (final : ℝ) :
    ∃ path : ℝ → ℝ, path stop = final ∧ ContinuousOn path (Icc start stop) ∧
      ∀ time ∈ Icc start stop, path time ∈ Icc low high → HasDerivAt path (flow time (path time)) time := by
  let reverse := fun time value => -flow (-time) value
  have good : BoxRegular reverse (-stop) (-start) low high := by
    have smooth := (ContDiffOn.comp (g := Function.uncurry flow) (f := fun pair : ℝ × ℝ => (-pair.1, pair.2))
      regular (s := Icc (-stop) (-start) ×ˢ Icc low high) (by fun_prop) (by
        rintro ⟨time, value⟩ ⟨⟨first, last⟩, mem⟩
        exact ⟨⟨le_neg.mp last, neg_le.mp first⟩, mem⟩))
    exact smooth.neg
  obtain ⟨solution, initial, eq, _⟩ := good.clipped_solution (neg_le_neg order) bounds final
  have within : MapsTo (fun time => -time) (Icc start stop) (Icc (-stop) (-start)) :=
    fun _ mem => ⟨neg_le_neg mem.2, neg_le_neg mem.1⟩
  refine ⟨fun time => solution (-time), initial,
    (HasDerivAt.continuousOn eq).comp (continuousOn_id.neg) within, ?_⟩
  intro time mem safe
  apply ((eq (-time) (within mem)).comp time (hasDerivAt_id' time).neg).congr_deriv
  simp only [reverse, projIcc_of_mem bounds safe, neg_neg, neg_mul_neg, mul_one]

end LongestPeriod
