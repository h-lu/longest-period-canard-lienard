module

public import Canard.OutletClosing

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Outlet
open Passage

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta exit bias span size price bound : ℝ}
  {route : Route fast slow fold height} {arc : Map} {parts : Plane → Pieces} {solve : ℝ → ℝ}

def track (solve : ℝ → ℝ) (level : ℝ) : Plane := (level, solve level)

structure Local (route : Route fast slow fold height) (delta exit bias : ℝ) (arc : Map)
    (parts : Plane → Pieces) (solve : ℝ → ℝ) : Prop where
  positive : 0 < delta
  ready : route.Ready (delta ^ 3)
  regular : ∀ᶠ data in 𝓝 (exit, bias), Regular route delta arc parts data
  zero : discrepancy parts (exit, bias) = 0
  sectionEq : ImplicitSection (discrepancy parts) exit bias solve
  speed : |deriv solve exit| ≤ 4 * route.gain (delta ^ 3)

theorem implicit_bias (pos : 0 < delta) (ready : route.Ready (delta ^ 3))
    (regular : ∀ᶠ data in 𝓝 (exit, bias), Regular route delta arc parts data)
    (zero : discrepancy parts (exit, bias) = 0) (smooth : ContDiffAt ℝ ∞ (inlet route arc) (exit, bias))
    (early : |fderiv ℝ (inlet route arc) (exit, bias) (1, 0)| ≤ 1)
    (bounded : |fderiv ℝ (inlet route arc) (exit, bias) (0, 1)| ≤ bound)
    (flat : route.gain (delta ^ 3) * (1 + bound) ≤ 1/2) :
    ∃ solve, Local route delta exit bias arc parts solve := by
  have runs := regular.mono fun _ info => info.raw
  have cost := route.gain_pos ready.positive
  have diff := vertical_derivative regular.self_of_nhds.smooth
  have nonzero : fderiv ℝ (discrepancy parts) (exit, bias) (0, 1) ≠ 0 := by
    intro vanishes
    rw [vanishes] at diff
    have paid := kernel_bound (curve := fun param => (exit, param)) ready runs smooth
      ((hasDerivAt_const bias exit).prodMk (hasDerivAt_id' bias)) rfl diff
    rw [abs_one, abs_zero, add_zero] at paid
    linarith only [paid, flat, mul_le_mul_of_nonneg_left bounded cost.le]
  obtain ⟨solve, sectionEq⟩ := implicit_section (regular.mono fun _ info => info.smooth) diff nonzero
  have tangent := (sectionEq.smooth.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have atBase : track solve exit = (exit, bias) := Prod.ext rfl sectionEq.center
  have vanish : HasDerivAt (fun level => discrepancy parts (track solve level)) 0 exit :=
    (hasDerivAt_const exit (discrepancy parts (exit, bias))).congr_of_eventuallyEq sectionEq.satisfies
  have slope := kernel_bound ready runs smooth ((hasDerivAt_id' exit).prodMk tangent) atBase vanish
  let value := deriv solve exit
  have boundD : |fderiv ℝ (inlet route arc) (exit, bias) (1, value)| ≤ 1 + |value| * bound := by
    rw [show ((1, value) : Plane) = (1, 0) + value • ((0, 1) : Plane) by ext <;> simp, map_add, map_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add early ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bounded (abs_nonneg _)
  refine ⟨solve, pos, ready, regular, zero, sectionEq, ?_⟩
  rw [abs_one] at slope
  change |value| ≤ _
  linarith only [slope, mul_le_mul_of_nonneg_left boundD cost.le,
    mul_le_mul_of_nonneg_right flat (abs_nonneg value)]

namespace Local
variable (chart : Local route delta exit bias arc parts solve)
include chart

theorem base : track solve exit = (exit, bias) := Prod.ext rfl chart.sectionEq.center

theorem near : Tendsto (track solve) (𝓝 exit) (𝓝 (exit, bias)) := by
  rw [← chart.base]
  exact tendsto_id.prodMk_nhds chart.sectionEq.smooth.self_of_nhds.continuousAt

theorem follows : ∀ᶠ level in 𝓝 exit,
    Regular route delta arc parts (track solve level) ∧ (parts (track solve level)).gap = 0 ∧
    ContDiffAt ℝ ∞ (track solve) level := by
  filter_upwards [chart.near.eventually chart.regular, chart.sectionEq.satisfies, chart.sectionEq.smooth]
    with level good same smooth
  exact ⟨good, same.trans chart.zero, contDiffAt_id.prodMk smooth⟩

theorem recovers (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∀ᶠ data in 𝓝 (exit, bias), data.2 ∈ Icc lower upper → ∀ orbit duration,
      Cycle (field fast slow (delta ^ 3) data.2) orbit duration → (fold + route.radius, data.1) ∈ orbit →
      solve data.1 = data.2 ∧ orbit = trace route delta arc data (parts data) ∧
        duration = durationAt route delta arc data (parts data) := by
  filter_upwards [chart.regular, chart.sectionEq.unique] with data good unique mem orbit duration cycle point
  obtain ⟨same, both⟩ := good.raw.identifies shape control chart.positive chart.ready mem cycle point
  exact ⟨unique.mp (same.trans chart.zero.symm), both⟩

end Local
end LongestPeriod.Outlet
