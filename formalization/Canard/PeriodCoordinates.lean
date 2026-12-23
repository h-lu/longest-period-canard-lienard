module

public import Canard.SectionChange

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod

structure Variation where
  pos : ℝ
  base : ℝ
  data : ℝ → Plane
  periods : ℝ → ℝ
  traces : ℝ → Set Plane

def Variation.point (curve : Variation) : Plane := (curve.pos, (curve.data curve.base).2)

structure RegularAt (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ)
    (curve : Variation) : Prop where
  start : (curve.data curve.base).1 = bias
  trace : curve.traces curve.base = orbit
  period : curve.periods curve.base = duration
  transverse : crossingSpeed fast curve.point ≠ 0
  moving : deriv curve.data curve.base ≠ 0
  nearby : ∀ᶠ param in 𝓝 curve.base, ContDiffAt ℝ ∞ curve.data param ∧ ContDiffAt ℝ ∞ curve.periods param ∧
    Cycle (field fast slow eps (curve.data param).1) (curve.traces param) (curve.periods param) ∧
    (curve.pos, (curve.data param).2) ∈ curve.traces param

structure SectionChart (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ)
    (curve : Variation) : Prop extends RegularAt fast slow eps bias orbit duration curve where
  recovers : ∃ read : Plane → ℝ, read (curve.data curve.base) = curve.base ∧
    ∀ᶠ data in 𝓝 (curve.data curve.base), ContDiffAt ℝ ∞ read data ∧ ∀ trace period,
      Cycle (field fast slow eps data.1) trace period → (curve.pos, data.2) ∈ trace →
      curve.data (read data) = data ∧ curve.traces (read data) = trace ∧ curve.periods (read data) = period

def Critical (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ) :=
  ∃ curve, RegularAt fast slow eps bias orbit duration curve ∧ deriv curve.periods curve.base = 0

def Multiplicity (fast slow : ℝ → ℝ) (eps bias : ℝ) (orbit : Set Plane) (duration : ℝ) (order : ℕ) :=
  ∃ curve, RegularAt fast slow eps bias orbit duration curve ∧ CriticalOrder curve.periods curve.base order

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias duration : ℝ} {orbit : Set Plane}
  {curve other : Variation} {point : Plane}

theorem RegularAt.cycle (arc : RegularAt fast slow eps bias orbit duration curve) :
    Cycle (field fast slow eps bias) orbit duration := by
  rw [← arc.start, ← arc.trace, ← arc.period]
  exact arc.nearby.self_of_nhds.2.2.1

theorem RegularAt.hit (arc : RegularAt fast slow eps bias orbit duration curve) : curve.point ∈ orbit := by
  rw [← arc.trace]
  exact arc.nearby.self_of_nhds.2.2.2

theorem RegularAt.relocate (arc : RegularAt fast slow eps bias orbit duration curve)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (hit : point ∈ orbit)
    (transverse : crossingSpeed fast point ≠ 0) :
    ∃ data : ℝ → Plane, data curve.base = (bias, point.2) ∧ deriv data curve.base ≠ 0 ∧
      ∀ᶠ param in 𝓝 curve.base, ContDiffAt ℝ ∞ data param ∧ (data param).1 = (curve.data param).1 ∧
        (point.1, (data param).2) ∈ curve.traces param := by
  obtain ⟨target, shift⟩ := arc.cycle.change_section shape control arc.hit hit arc.transverse transverse
  have atBase : curve.data curve.base = (bias, curve.point.2) := Prod.ext arc.start rfl
  have smooth := arc.nearby.self_of_nhds.1
  have near : Tendsto curve.data (𝓝 curve.base) (𝓝 (bias, curve.point.2)) := atBase ▸ smooth.continuousAt.tendsto
  refine ⟨fun param => ((curve.data param).1, target (curve.data param)), ?_,
    section_regular shift.smooth.self_of_nhds shift.vertical (smooth.differentiableAt (by simp)) arc.moving atBase, ?_⟩
  · exact Prod.ext arc.start ((congrArg target atBase).trans shift.center)
  filter_upwards [arc.nearby, near.eventually shift.smooth, near.eventually shift.sends] with param good reg sends
  exact ⟨good.1.fst.prodMk (reg.comp _ good.1), rfl, sends _ _ good.2.2.1 good.2.2.2⟩

namespace SectionChart
variable (chart : SectionChart fast slow eps bias orbit duration curve)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include chart shape control

theorem transition (arc : RegularAt fast slow eps bias orbit duration other) :
    ∃ coord : ℝ → ℝ, coord other.base = curve.base ∧ PeriodChange curve.periods coord other.periods other.base ∧
      ∀ᶠ param in 𝓝 other.base, (curve.data (coord param)).1 = (other.data param).1 ∧
        curve.traces (coord param) = other.traces param := by
  obtain ⟨data, base, moving, nearby⟩ := arc.relocate shape control chart.toRegularAt.hit chart.transverse
  have start : data other.base = curve.data curve.base := base.trans (Prod.ext chart.start.symm rfl)
  obtain ⟨read, center, unique⟩ := chart.recovers
  let coord := read ∘ data
  have initial : coord other.base = curve.base := (congrArg read start).trans center
  have near : Tendsto data (𝓝 other.base) (𝓝 (curve.data curve.base)) :=
    start ▸ nearby.self_of_nhds.1.continuousAt.tendsto
  have matched : ∀ᶠ param in 𝓝 other.base, ContDiffAt ℝ ∞ coord param ∧ curve.data (coord param) = data param ∧
      curve.traces (coord param) = other.traces param ∧ curve.periods (coord param) = other.periods param := by
    filter_upwards [near.eventually unique, nearby, arc.nearby] with param recover ready now
    exact ⟨recover.1.comp _ ready.1, recover.2 _ _ (by rw [ready.2.1]; exact now.2.2.1) ready.2.2⟩
  have regular : deriv coord other.base ≠ 0 := by
    have diff : DifferentiableAt ℝ curve.data (coord other.base) := by
      rw [initial]; exact chart.nearby.self_of_nhds.1.differentiableAt (by simp)
    have equal : curve.data ∘ coord =ᶠ[𝓝 other.base] data := matched.mono fun _ info => info.2.1
    have same := (diff.hasDerivAt.scomp other.base
      (matched.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt).deriv.symm.trans equal.deriv_eq
    intro zero
    rw [zero, zero_smul] at same
    exact moving same.symm
  refine ⟨coord, initial, ⟨?_, matched.mono fun _ info => info.1, regular, matched.mono fun _ info => info.2.2.2.symm⟩, ?_⟩
  · rw [initial]
    exact chart.nearby.mono fun _ good => good.2.1
  filter_upwards [matched, nearby] with param info current
  exact ⟨(congrArg Prod.fst info.2.1).trans current.2.1, info.2.2.1⟩

theorem critical_iff : Critical fast slow eps bias orbit duration ↔ deriv curve.periods curve.base = 0 := by
  constructor
  · rintro ⟨other, arc, zero⟩
    obtain ⟨coord, center, change, _⟩ := chart.transition shape control arc
    rwa [change.critical, center] at zero
  exact fun zero => ⟨curve, chart.toRegularAt, zero⟩

theorem multiplicity_iff (order : ℕ) :
    Multiplicity fast slow eps bias orbit duration order ↔ CriticalOrder curve.periods curve.base order := by
  constructor
  · rintro ⟨other, arc, zero⟩
    obtain ⟨coord, center, change, _⟩ := chart.transition shape control arc
    rwa [change.multiplicity, center] at zero
  exact fun zero => ⟨curve, chart.toRegularAt, zero⟩

end SectionChart
end LongestPeriod
