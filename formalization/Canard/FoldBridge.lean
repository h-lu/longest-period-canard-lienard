module

public import Canard.FoldFamily
public import Canard.FoldPassage

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage

def upperArc (fold height eta delta bias stop radius port : ℝ) (path jump : ℝ → ℝ) :=
  piece fold height eta delta bias stop path ∪ graphPiece jump (fold + radius) port

def upperTime (fast slow : ℝ → ℝ) (fold eta delta bias stop radius port : ℝ) (path jump : ℝ → ℝ) :=
  duration slow fold eta delta bias stop path + Jump.time fast jump (fold + radius) port

variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper eta radius cut port : ℝ}
  {deltas bases : Index → ℝ} {stops : Index × ℝ → ℝ} {paths : Index × ℝ → ℝ → ℝ}

theorem Wide.fan (passage : Wide along fast slow fold height eta radius deltas bases stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ᶠ idx in along, Fan fast slow fold (deltas idx) (eta / deltas idx ^ 2) (bases idx) (radius / deltas idx)
      (Airy.airyPole / 2) (Airy.airyPole + 1) (deltas idx) (fun bias => paths (idx, bias)) (fun bias => stops (idx, bias)) := by
  have pos := airy_pole.positive
  have near := (passage.stop_limit shape control units).eventually
    (Icc_mem_nhds (half_lt_self pos) (lt_add_one _))
  filter_upwards [tube_eventually.mp passage.entrance.boxes, tube_eventually.mp passage.departure.boxes,
    tube_eventually.mp passage.entrance.solutions, tube_eventually.mp passage.departure.solutions,
    tube_eventually.mp near] with idx enter out crossing exit range
  exact ⟨half_pos pos, enter, out, crossing, exit, fun _ mem => range _ mem⟩

theorem Wide.start_admissible (passage : Wide along fast slow fold height eta radius deltas bases stops paths)
    (shape : H1 fast fold height) (sections : Branch.Sections fast slow fold height cut (height - eta) port) :
    ∀ᶠ idx in along, ∀ bias ∈ Icc (-deltas idx) (deltas idx), sections.middlePart.Accepts (height - eta)
      (-startAt fold eta (deltas idx) (paths (idx, bias))) := by
  have inner := sections.middlePart.inner
  have result := (passage.entrance.start_limit shape).neg.eventually (Ioo_mem_nhds inner.1 inner.2)
  filter_upwards [tube_eventually.mp result] with idx fits
  intro bias mem
  exact ⟨by rw [sub_self, abs_zero]; exact sections.middlePart.window.positive.le, Ioo_subset_Ioc_self (fits bias mem)⟩

theorem Wide.exit_admissible (passage : Wide along fast slow fold height eta radius deltas bases stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    {size : ℝ} (pos : 0 < size) : ∀ᶠ idx in along, ∀ bias ∈ Icc (-deltas idx) (deltas idx),
    |exitAt height (deltas idx) (stops (idx, bias)) - height| ≤ size := by
  have near := (passage.exit_limit shape control units).sub_const height
  rw [sub_self] at near
  exact tube_eventually.mp (near.eventually (Icc_mem_nhds (neg_lt_zero.mpr pos) pos) |>.mono fun _ mem => abs_le.mpr mem)

theorem piece_avoid {delta bias stop : ℝ} {path : ℝ → ℝ} (positive : 0 < delta) (high : eta < height) :
    Central.avoidsLowerRay (piece fold height eta delta bias stop path) := by
  rintro _ ⟨time, mem, rfl⟩ _
  have before := mul_le_mul_of_nonneg_left mem.1 (sq_nonneg delta)
  rw [mul_neg, mul_div_cancel₀ _ (pow_pos positive 2).ne'] at before
  simp only [position, inner, zero_add, one_mul]
  linarith

theorem Wide.prepare (passage : Wide along fast slow fold height eta radius deltas bases stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (data : Scale along deltas bases) (sections : Branch.Sections fast slow fold height cut (height - eta) port)
    (channel : Jump.Channel fast slow height (fold + radius) port) (scale : ℝ) :
    ∀ᶠ idx in along, let delta := deltas idx; let eps := delta ^ 3
      let start := fun bias => startAt fold eta delta (paths (idx, bias))
      let exit := fun bias => exitAt height delta (stops (idx, bias))
      ∃ jumps : ℝ → ℝ → ℝ, (∀ bias ∈ Central.window scale eps, |bias| ≤ 1 ∧ channel.Run eps bias (exit bias) (jumps bias)) ∧
        sections.Input scale eps start (fun bias => jumps bias port)
          (fun bias => upperArc fold height eta delta bias (stops (idx, bias)) radius port (paths (idx, bias)) (jumps bias))
          (fun bias => upperTime fast slow fold eta delta bias (stops (idx, bias)) radius port (paths (idx, bias)) (jumps bias)) := by
  have small := data.cube.mono_right nhdsWithin_le_nhds
  have tiny : Tendsto (fun idx => deltas idx ^ 3 * channel.cost) along (𝓝 0) := by simpa using small.mul_const channel.cost
  have room := half_pos sections.rightPart.window.positive
  filter_upwards [data.nested scale, data.positive, passage.fan shape control units, passage.start_admissible shape sections,
    passage.exit_admissible shape control units (half_pos channel.positive), passage.exit_admissible shape control units room,
    tube_eventually.mp (passage.physical shape control), data.cube.eventually (channel.transfer scale),
    tiny.eventually (ge_mem_nhds room)] with idx subset positive fan fits near close actual transfer tight
  intro delta eps start exit
  obtain ⟨first, last⟩ := fan.continuous shape control
  have entryCont : ContinuousOn start (Central.window scale eps) := continuousOn_const.add
    (continuousOn_const.mul (first.mono subset))
  have exitCont : ContinuousOn exit (Central.window scale eps) := continuousOn_const.add
    (continuousOn_const.mul (last.mono subset))
  obtain ⟨jumps, runs, cont⟩ := transfer.2 exit exitCont (fun _ mem => near _ (subset mem))
  have bounded (bias : ℝ) (mem : bias ∈ Central.window scale eps) : |bias| ≤ 1 := (abs_le.mpr mem).trans transfer.1
  refine ⟨jumps, fun _ mem => ⟨bounded _ mem, runs _ mem⟩, entryCont, cont, fun _ mem => fits _ (subset mem), ?_, ?_⟩
  · intro bias mem
    have estimate := (runs bias mem).estimate (pow_pos positive 3) (bounded _ mem) port (right_mem_Icc.mpr channel.order.le)
    refine ⟨?_, sections.beyond.1, (sections.beyond.2.trans sections.rightPart.inner.2).le⟩
    exact (abs_sub_le _ (exit bias) height).trans ((add_le_add (estimate.trans tight) (close _ (subset mem))).trans_eq
      (add_halves _))
  · intro bias mem
    have forward := (actual bias (subset mem)).1
    exact ⟨forward.append ((runs bias mem).physical shape),
      (piece_avoid positive passage.entrance.inside.2).union (runs bias mem).avoid⟩

end LongestPeriod.Passage
