module

public import Canard.ScalarRead

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod

variable {fast slow : ℝ → ℝ} {fold height lower upper start stop eps : ℝ} {base : Plane}
  {paths : Plane → ℝ → ℝ} {bias entries initial hits : Plane → ℝ}

theorem Jump.Channel.regular_end {channel : Channel fast slow height start stop}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (runs : ∀ᶠ data in 𝓝 base, channel.Run eps data.2 data.1 (paths data)) :
    ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ (fun input => paths input stop) data ∧
      ContDiffAt ℝ ∞ (fun input => time fast (paths input) start stop) data := by
  let zone := {point : ScalarRead.Variable | fast point.2.1 < point.2.2}
  let rate := fun point : ScalarRead.Variable => eps * velocity fast slow point.1.2 point.2.1 point.2.2
  let price := fun point : ScalarRead.Variable => (point.2.2 - fast point.2.1)⁻¹
  have opened : IsOpen zone := isOpen_lt (shape.smooth.continuous.comp continuous_snd.fst) continuous_snd.snd
  have := shape.smooth
  have := control.smooth
  have reg : ContDiffOn ℝ ∞ rate zone := by
    intro point mem
    have nonzero : point.2.2 - fast point.2.1 ≠ 0 := (sub_pos.mpr mem).ne'
    unfold rate velocity
    exact (show ContDiffAt ℝ ∞ _ point by fun_prop (disch := assumption)).contDiffWithinAt
  have cost : ContDiffOn ℝ ∞ price zone := by
    intro point mem
    have nonzero : point.2.2 - fast point.2.1 ≠ 0 := (sub_pos.mpr mem).ne'
    unfold price
    exact (show ContDiffAt ℝ ∞ _ point by fun_prop (disch := assumption)).contDiffWithinAt
  have order := channel.order.le
  have ready := ScalarRead.readings (base := base) (paths := paths) (params := id) opened reg cost
    (left_mem_Icc.mpr order)
  have first : (fun input => paths input start) =ᶠ[𝓝 base] Prod.fst := runs.mono fun _ run => run.begins
  obtain ⟨_, smooth⟩ := ready (by
    filter_upwards [runs, first.eventuallyEq_nhds] with data run same
    exact ⟨contDiffAt_id, contDiffAt_fst.congr_of_eventuallyEq same, fun _ mem =>
      ⟨(channel.gap _ mem).trans_le (run.bounded mem).1, run.equation _ mem⟩⟩)
  exact smooth.fixed (right_mem_Icc.mpr order)

namespace Branch
variable {curve speed : ℝ → ℝ} {cut root level scale : ℝ} {station : Station curve speed cut root level}

theorem Station.regular_end (ready : station.Responsive scale eps) (pos : 0 < eps)
    (runs : ∀ᶠ data in 𝓝 base, station.Run eps (bias data) (entries data) (initial data) (paths data) (hits data) ∧
      |bias data| ≤ scale * eps ∧ ContDiffAt ℝ ∞ bias data ∧ ContDiffAt ℝ ∞ entries data ∧
      ContDiffAt ℝ ∞ initial data) :
    ∀ᶠ data in 𝓝 base, ContDiffAt ℝ ∞ hits data ∧
      ContDiffAt ℝ ∞ (fun input => time speed eps (bias input) (hits input) (paths input)) data := by
  let zone := {point : ScalarRead.Variable | 0 < speed point.2.2 - point.1.1}
  let rate := fun point : ScalarRead.Variable => velocity curve speed eps point.1.1 point.1.2 point.2.1 point.2.2
  let price := fun point : ScalarRead.Variable => (eps * (speed point.2.2 - point.1.1))⁻¹
  have := station.box.smooth
  have := station.box.regular
  have opened : IsOpen zone := isOpen_lt continuous_const
    ((station.box.regular.continuous.comp continuous_snd.snd).sub continuous_fst.fst)
  have reg : ContDiffOn ℝ ∞ rate zone := by
    intro point mem
    have good : 0 < speed point.2.2 - point.1.1 := mem
    unfold rate velocity
    exact (show ContDiffAt ℝ ∞ _ point by fun_prop (disch := positivity)).contDiffWithinAt
  have cost : ContDiffOn ℝ ∞ price zone := by
    intro point mem
    have good : 0 < speed point.2.2 - point.1.1 := mem
    unfold price
    exact (show ContDiffAt ℝ ∞ _ point by fun_prop (disch := positivity)).contDiffWithinAt
  have order := (station.window.long.trans station.window.order).le
  have useData := ScalarRead.readings (base := base) (paths := paths) (params := fun input => (bias input, entries input))
    opened reg cost (left_mem_Icc.mpr order)
  have first : (fun input => paths input 0) =ᶠ[𝓝 base] initial := runs.mono fun _ run => run.1.start
  obtain ⟨_, smooth⟩ := useData (by
    filter_upwards [runs, first.eventuallyEq_nhds] with data run same
    exact ⟨run.2.2.1.prodMk run.2.2.2.1, run.2.2.2.2.congr_of_eventuallyEq same, fun _ mem =>
      ⟨station.box.speed_pos (run.2.1.trans ready.1) (run.1.track.bounded mem), run.1.track.equation _ mem⟩⟩)
  have center := runs.self_of_nhds
  have mem := Ioo_subset_Icc_self center.1.inside
  have sign := (ready.2 _ (center.2.1.trans ready.1) _ _ _ center.1.track _ mem).trans_lt
    (neg_lt_zero.mpr station.box.moves_pos)
  refine smooth.crossing (hit := hits) (target := cut) ?_ (center.1.track.equation _
    ⟨station.window.long.le.trans mem.1, mem.2⟩) sign.ne
  filter_upwards [runs] with data run
  refine ⟨⟨station.window.long.trans run.1.inside.1, run.1.inside.2⟩, ?_⟩
  intro time inside
  constructor
  · intro eq
    rcases lt_trichotomy time (hits data) with early | exactTime | late
    · exact False.elim ((run.1.before time ⟨inside.1.le, early⟩).ne' eq)
    · exact exactTime
    exact False.elim ((run.1.after time ⟨late, inside.2.le⟩).ne eq)
  rintro rfl
  exact run.1.hit

end Branch
end LongestPeriod
