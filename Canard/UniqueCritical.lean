module

public import Canard.AllCritical

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod
open Competitor

variable {fast slow : ℝ → ℝ} {fold height lower upper coeff eps bias duration : ℝ} {orbit : Set Plane}

theorem Critical.cycle (point : Critical fast slow eps bias orbit duration) :
    Cycle (field fast slow eps bias) orbit duration := by
  obtain ⟨_, arc, _⟩ := point
  exact arc.cycle

theorem CriticalOrder.unique {period : ℝ → ℝ} {point : ℝ} {first second : ℕ}
    (one : CriticalOrder period point first) (two : CriticalOrder period point second) : first = second :=
  le_antisymm (le_of_not_gt fun greater => two.2.2 (one.2.1 _ greater))
    (le_of_not_gt fun greater => one.2.2 (two.2.1 _ greater))

theorem Multiplicity.unique (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    {curve : Variation} (chart : SectionChart fast slow eps bias orbit duration curve) {first second : ℕ}
    (one : Multiplicity fast slow eps bias orbit duration first)
    (two : Multiplicity fast slow eps bias orbit duration second) : first = second :=
  ((chart.multiplicity_iff shape control _).mp one).unique ((chart.multiplicity_iff shape control _).mp two)

namespace Passage

theorem SharpFamily.stationary {labels biases periods minima : ℝ → ℝ} {traces : ℝ → Set Plane}
    (peak : SharpFamily fast slow fold height lower upper labels biases periods minima traces)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∀ᶠ param in 𝓝[>] (0 : ℝ), Critical fast slow param (biases param) (traces param) (periods param) ∧
      ∀ order, Multiplicity fast slow param (biases param) (traces param) (periods param) order ↔ order = 1 := by
  obtain ⟨route, laps, _, threshold, _, depth, _, arcs⟩ := peak.comparison
  filter_upwards [arcs, self_mem_nhdsWithin] with param data positive
  obtain ⟨arc, same, trace, time⟩ := data
  have chart := (arc.projected _ arc.inside).section_chart shape control positive arc.positive (arc.high.trans arc.inside.1)
  rw [← same, ← trace, ← time]
  have simple := (chart.multiplicity_iff shape control 1).mpr arc.sharp.simple
  exact ⟨(chart.critical_iff shape control).mpr arc.sharp.1, fun order =>
    ⟨fun other => other.unique shape control chart simple, fun eq => eq.symm ▸ simple⟩⟩

theorem zero_order_only (inputs : LocalData fast slow fold height lower upper 0 coeff) :
    ∃ radius > 0, ∀ᶠ param in 𝓝[>] (0 : ℝ), ∀ bias orbit duration,
      Critical fast slow param bias orbit duration → separation fast fold height bias orbit < radius →
      ∀ target trace time, Critical fast slow param target trace time → separation fast fold height target trace < radius →
        bias = target ∧ orbit = trace ∧ duration = time := by
  obtain ⟨route, laps, recog⟩ := recognizes inputs.shape inputs.bias inputs.units
  obtain ⟨labels, peaks⟩ := recog.atlas.window_peaks inputs
  obtain ⟨threshold, high, depth, deep, arcs⟩ := recog.atlas.peak_arc inputs peaks
  obtain ⟨radius, positive, cover⟩ := recog.cover inputs.shape inputs.bias inputs.units threshold deep
  have cases := cover.classifies inputs.shape inputs.bias high (arcs.mono fun _ arc => arc.projected)
  refine ⟨radius, positive, ?_⟩
  filter_upwards [cases, arcs] with param all arc
  intro bias orbit duration left near target trace time right close
  obtain ⟨first, mem, zero, one⟩ := ((all _ _ _ left.cycle near).2 left).2
  obtain ⟨second, inside, stationary, two⟩ := ((all _ _ _ right.cycle close).2 right).2
  have same := ((arc.critical first mem).mp zero).trans ((arc.critical second inside).mp stationary).symm
  subst second
  exact ⟨one.1.symm.trans two.1, one.2.1.symm.trans two.2.1, one.2.2.symm.trans two.2.2⟩

theorem zero_order_critical (inputs : LocalData fast slow fold height lower upper 0 coeff) :
    ∃ (labels biases periods minima : ℝ → ℝ) (traces : ℝ → Set Plane),
      SharpFamily fast slow fold height lower upper labels biases periods minima traces ∧
      (fun param => periods param - periodModel fast slow fold height (cubeRoot param)) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) ∧
      (∃ radius > 0, ∀ᶠ param in 𝓝[>] (0 : ℝ),
        separation fast fold height (biases param) (traces param) < radius ∧
        Critical fast slow param (biases param) (traces param) (periods param) ∧
        (∀ order, Multiplicity fast slow param (biases param) (traces param) (periods param) order ↔ order = 1) ∧
        ∀ bias orbit duration, Cycle (field fast slow param bias) orbit duration →
          separation fast fold height bias orbit < radius →
          Defeats (periods param) (biases param) (traces param) duration bias orbit ∧
          (Critical fast slow param bias orbit duration ↔
            bias = biases param ∧ orbit = traces param ∧ duration = periods param)) ∧
      (Gaps fast slow fold height lower → ∀ᶠ param in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ orbit duration,
        Cycle (field fast slow param bias) orbit duration →
          Defeats (periods param) (biases param) (traces param) duration bias orbit) := by
  obtain ⟨labels, biases, periods, minima, traces, peak, expansion, ⟨wide, first, longest⟩, global⟩ := zero_order_longest inputs
  obtain ⟨narrow, second, only⟩ := zero_order_only inputs
  have positive := lt_min first second
  refine ⟨_, _, _, _, _, peak, expansion, ⟨_, positive, ?_⟩, global⟩
  filter_upwards [peak.separation_limit.eventually_lt_const positive, peak.stationary inputs.shape inputs.bias,
    only, longest] with param near data unique best
  refine ⟨near, data.1, data.2, ?_⟩
  intro bias orbit duration cycle close
  obtain ⟨one, two⟩ := lt_min_iff.mp close
  refine ⟨best.2 _ _ _ cycle one, fun critical => unique _ _ _ critical two _ _ _ data.1 (lt_min_iff.mp near).2, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact data.1

end Passage
end LongestPeriod
