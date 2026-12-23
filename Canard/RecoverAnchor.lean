module

public import Canard.RecoverMatch

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {fold height lower upper cut level port low high room : ℝ}

theorem Branch.Sections.recover (sections : Branch.Sections fast slow fold height cut level port)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (corridor : Central.Corridor fast slow cut low high room) (scale : ℝ) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ starts entries arcs times, sections.Input scale eps starts entries arcs times →
      ∀ bias ∈ Icc lower upper, |bias| ≤ scale * eps → ∀ orbit duration,
      Cycle (field fast slow eps bias) orbit duration → (arcs bias ∩ orbit).Nonempty →
      ∃ stop finish path before after, sections.Circuit low high eps bias (starts bias) (entries bias)
        stop finish path before after (arcs bias) (times bias) := by
  obtain ⟨radius, good, transport⟩ := corridor.transport shape control (sections.short shape) scale
  filter_upwards [self_mem_nhdsWithin, transport, sections.return_family shape control scale good]
    with eps pos solves build starts entries arcs times data bias member small orbit duration cycle hit
  have inside : bias ∈ Central.window scale eps := abs_le.mp small
  obtain ⟨before, after, stops, finishes, legs, family⟩ := build _ _ _ _ data
  obtain ⟨point, here, there⟩ := hit
  obtain ⟨path, closed⟩ := family.recover shape control corridor.toBand pos solves member inside cycle
    ⟨point, Or.inl (Or.inr here), there⟩
  exact ⟨stops bias, finishes bias, path, before bias, after bias, data.top _ inside, legs _ inside, closed⟩

namespace Passage

variable {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ} {route : Route fast slow fold height}
  {stops : Index × ℝ → ℝ} {paths : Index × ℝ → ℝ → ℝ}

theorem Wide.recover (wide : Wide along fast slow fold height route.eta route.radius deltas bases stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (data : Scale along deltas bases) :
    ∀ᶠ idx in along, ∀ bias ∈ Icc lower upper, |bias| < route.scale * deltas idx ^ 3 → ∀ orbit period,
      Cycle (field fast slow (deltas idx ^ 3) bias) orbit period → mark fold height (deltas idx) (bases idx) ∈ orbit →
      ∃ lap, route.Anchor (deltas idx) (height - deltas idx ^ 2 * bases idx) lap ∧ lap.bias = bias := by
  have ready := wide.prepare shape control units data route.sections route.channel route.scale
  have recover := route.sections.recover shape control route.corridor route.scale
  filter_upwards [ready, data.cube.eventually recover, data.nested route.scale,
    tube_eventually.mp (wide.entrance.approach shape), tube_eventually.mp (wide.forward shape control units route.departure),
    tube_eventually.mp wide.entrance.solutions, tube_eventually.mp wide.departure.solutions]
    with idx given close nested past future crossings departures bias member tiny orbit period cycle hit
  obtain ⟨jumps, jump, input⟩ := given
  have mem : bias ∈ Central.window route.scale (deltas idx ^ 3) := abs_le.mp tiny.le
  have first := crossings _ (nested mem)
  have last := departures _ (nested mem)
  obtain ⟨bounded, fastPart⟩ := jump _ mem
  obtain ⟨start, finish, center, before, after, circuit⟩ := close _ _ _ _ input bias member tiny.le orbit period cycle
    (by
      refine ⟨_, Or.inl ?_, hit⟩
      refine ⟨-bases idx, ⟨neg_le_neg first.whereAt.2, (neg_nonpos.mpr first.whereAt.1).trans last.pos.le⟩, ?_⟩
      have zero : paths (idx, bias) (-bases idx) = 0 := first.initial
      simp [mark, position, inner, zero, sub_eq_add_neg])
  let lap : Lap := ⟨bias, stops (idx, bias), start, finish, paths (idx, bias), jumps bias, center, before, after⟩
  exact ⟨lap, ⟨⟨tiny, bounded, fastPart, circuit⟩, past _ (nested mem), future _ (nested mem)⟩, rfl⟩

end Passage
end LongestPeriod
