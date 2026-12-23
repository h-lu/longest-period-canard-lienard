module

public import Canard.ShiftedCost

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Branch

variable {curve speed weight path other : ℝ → ℝ} {eps bias target entry next initial second stop finish : ℝ}
  {cut root level layer size lip : ℝ} {station : Station curve speed cut root level}

def Station.edge (station : Station curve speed cut root level) (eps layer next : ℝ) :=
  (station.span * Real.exp (-(decay station.small station.large / eps * layer)) +
    eps / decay station.small station.large + |next - level| + 3 * layer) / station.small

theorem Fare.along (fare : Fare station weight size lip) (tiny : |bias| ≤ station.small)
    (run : station.Run eps bias entry initial path stop) :
    ContinuousOn (fun clock => integrand speed weight bias (path clock)) (Icc 0 station.length) :=
  (fare.continuous.comp_continuousOn run.track.continuous).div₀
    ((station.box.regular.continuous.comp_continuousOn run.track.continuous).sub continuousOn_const)
    (fun _ mem => (station.box.speed_pos tiny (run.track.bounded mem)).ne')

namespace Aligned
variable (pair : Aligned station eps layer bias target entry next initial second path other stop finish)
include pair

theorem edge_bound {clock : ℝ} (inside : clock ∈ uIcc (2 * layer) (2 * layer + (next - entry))) :
    clock ∈ Icc 0 station.length ∧ |root - other clock| ≤ station.edge eps layer next := by
  have close := abs_le.mp pair.close
  have limits := uIcc_subset_Icc (a₂ := layer) (b₂ := 3 * layer)
    (show 2 * layer ∈ Icc layer (3 * layer) from ⟨by linarith [pair.width], by linarith [pair.width]⟩)
    ⟨by linarith, by linarith⟩ inside
  have valid : clock ∈ Icc 0 station.length := by
    have both := pair.range.1
    exact uIcc_subset_Icc ⟨by linarith [pair.width], both.trans pair.range.2.1⟩
      ⟨by linarith [pair.width], by linarith [pair.room]⟩ inside
  have track := pair.last.track
  have contraction := div_pos station.box.decay_pos pair.pos
  have span := track.gap_bound station.box.toStrip (left_mem_Icc.mpr track.length_nonneg)
  have estimate := (track.decays station.box pair.pos pair.near valid).trans (add_le_add_left
    (mul_le_mul span (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left limits.1 contraction.le)))
      (Real.exp_pos _).le ((abs_nonneg _).trans span)) _)
  have rootMem : root ∈ Icc station.lo station.hi :=
    ⟨(station.window.inside.1.trans station.inner.1).le, station.inner.2.le⟩
  refine ⟨valid, ?_⟩
  rw [Station.edge, le_div_iff₀' station.box.positive, abs_sub_comm]
  apply (secant_lower station.box.diff station.box.slopes rootMem (track.bounded valid)).trans
  rw [station.exactLevel]
  unfold Station.span
  unfold gap at estimate
  rw [abs_le] at estimate ⊢
  constructor <;> linarith [limits.2, valid.1, le_abs_self (next - level), neg_le_abs (next - level)]

theorem integral_bound (fare : Fare station weight size lip) :
    let wide := station.wide |second - initial| |next - entry| |target - bias|
    let late := station.late eps layer wide |next - entry| |target - bias|
    |integral speed weight target finish other - integral speed weight bias stop path -
      (next - entry) * integrand speed weight 0 root| ≤
    lip * (|target - bias| + wide) * (2 * layer) +
    lip * (|target| + station.edge eps layer next) * |next - entry| +
    lip * (|target - bias| + late) * station.length + size * (late / moves station.small station.large) := by
  dsimp only
  have close := (abs_le.mp pair.close).1
  have here := pair.range
  refine shifted_cost (fare.along pair.tiny pair.first) (fare.along pair.near pair.last)
    (by linarith [pair.width]) here.1 here.2.1 (by linarith [pair.width]) pair.room
    ⟨station.window.long.le.trans pair.last.inside.1.le, pair.last.inside.2.le⟩ pair.stop_bound ?_ ?_ ?_
    (fun _ mem => fare.bound _ pair.near _ (pair.last.track.bounded mem))
  · intro clock mem
    have valid := Icc_subset_Icc_right (here.1.trans here.2.1) mem
    exact (fare.change _ pair.tiny _ pair.near _ (pair.first.track.bounded valid) _
      (pair.last.track.bounded valid)).trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (pair.wide_bound valid) _) fare.pos)
  · intro clock mem
    obtain ⟨valid, near⟩ := pair.edge_bound mem
    have start : root ∈ Icc station.lo station.hi :=
      ⟨(station.window.inside.1.trans station.inner.1).le, station.inner.2.le⟩
    have bound := fare.change 0 ((abs_zero : |(0 : ℝ)| = 0).le.trans station.box.positive.le)
      _ pair.near _ start _ (pair.last.track.bounded valid)
    rw [sub_zero] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add_right near _) fare.pos)
  intro clock mem
  have earlier := mem.1
  have later := mem.2
  have valid : clock ∈ Icc 0 station.length := ⟨by linarith [pair.width], later.trans here.2.1⟩
  have shifted : clock + (next - entry) ∈ Icc 0 station.length :=
    ⟨by linarith [pair.width], by linarith [pair.room]⟩
  exact (fare.change _ pair.tiny _ pair.near _ (pair.first.track.bounded valid) _
    (pair.last.track.bounded shifted)).trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (pair.late_bound mem) _) fare.pos)

end Aligned
end LongestPeriod.Branch
