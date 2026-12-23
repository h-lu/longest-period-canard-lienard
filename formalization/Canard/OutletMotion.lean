module

public import Canard.MixedRates

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Outlet
open Passage

structure Motion (fast slow : ℝ → ℝ) (start port delta bias exit step change : ℝ) (path : ℝ → ℝ)
    (graph clock : Plane → ℝ) : Prop where
  center : ∀ level ∈ Icc start exit, graph (0, level) = path level
  terminal : ∀ᶠ param in 𝓝 (0 : ℝ), graph (param, exit + param * step) = port ∧ clock (param, exit + param * step) = 0
  smooth : ∀ level ∈ Icc start exit, ∀ᶠ param in 𝓝 (0 : ℝ),
    ContDiffAt ℝ ∞ graph (param, level) ∧ ContDiffAt ℝ ∞ clock (param, level)
  equation : ∀ level ∈ Icc start exit, ∀ᶠ param in 𝓝 (0 : ℝ),
    HasDerivAt (fun point => graph (param, point))
      ((level - fast (graph (param, level))) / (delta ^ 3 * (bias + param * change - slow (graph (param, level))))) level ∧
    HasDerivAt (fun point => clock (param, point)) (density slow (bias + param * change) (graph (param, level))) level

def force (slow : ℝ → ℝ) (port bias change : ℝ) (path : ℝ → ℝ) (graph : Plane → ℝ) (level : ℝ) :=
  -(bias - slow (path level)) * horizontal graph 0 level + change * (port - path level)

def priceRate (slow : ℝ → ℝ) (bias change : ℝ) (path : ℝ → ℝ) (graph : Plane → ℝ) (level : ℝ) :=
  (deriv slow (path level) * horizontal graph 0 level - change) / (bias - slow (path level)) ^ 2

variable {fast slow path : ℝ → ℝ} {fold height lower upper start port radius price cut size delta bias exit level
  step change : ℝ} {graph clock : Plane → ℝ}

theorem affine_diff (origin rate : ℝ) : HasDerivAt (fun param => origin + param * rate) rate 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const rate).const_add origin)

namespace Motion
variable (move : Motion fast slow start port delta bias exit step change path graph clock)
include move

theorem base (mem : level ∈ Icc start exit) :
    HasDerivAt (fun param => graph (param, level)) (horizontal graph 0 level) 0 :=
  horizontal_diff (move.smooth _ mem).self_of_nhds.1

theorem last (order : start ≤ exit) :
    horizontal graph 0 exit + step * approachRate fast slow (delta ^ 3) bias path exit = 0 ∧
    horizontal clock 0 exit + step * density slow bias (path exit) = 0 := by
  have here := right_mem_Icc.mpr order
  have regular := (move.smooth _ here).self_of_nhds
  have eq := (move.equation _ here).self_of_nhds
  have first := moving_zero (levels := fun param => exit + param * step)
    (by simpa using regular.1 : ContDiffAt ℝ ∞ graph (0, exit + 0 * step))
    (by simpa [approachRate] using eq.1 : HasDerivAt (fun point => graph (0, point))
      (approachRate fast slow (delta ^ 3) bias (fun point => graph (0, point)) exit) (exit + 0 * step))
    (affine_diff exit step) (move.terminal.mono fun _ both => both.1)
  have second := moving_zero (levels := fun param => exit + param * step)
    (by simpa using regular.2 : ContDiffAt ℝ ∞ clock (0, exit + 0 * step))
    (by simpa using eq.2 : HasDerivAt (fun point => clock (0, point))
      (density slow bias (graph (0, exit))) (exit + 0 * step))
    (affine_diff exit step) (move.terminal.mono fun _ both => both.2)
  simpa only [zero_mul, add_zero, approachRate, move.center _ here] using And.intro first second

theorem price_diff (control : H2 slow fold lower upper) (mem : level ∈ Icc start exit)
    (speed : 0 < bias - slow (path level)) :
    HasDerivAt (horizontal clock 0) (priceRate slow bias change path graph level) level := by
  apply exchange ((move.smooth _ mem).mono fun _ both => both.2) ((move.equation _ mem).mono fun _ both => both.2)
  have vel := ((contDiff_infty_iff_deriv.mp control.smooth).1 _).hasDerivAt.comp 0 (move.base mem)
  have ne : bias + 0 * change - slow (graph (0, level)) ≠ 0 := by simpa [move.center _ mem] using speed.ne'
  apply (((affine_diff bias change).sub vel).fun_inv ne).congr_deriv
  simp only [priceRate, move.center _ mem, Pi.sub_apply, zero_mul, add_zero, Function.comp_apply, neg_sub]

theorem position_diff (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : 0 < delta) (mem : level ∈ Icc start exit) (speed : 0 < bias - slow (path level)) :
    HasDerivAt (horizontal graph 0)
      ((damping fast slow bias path level * horizontal graph 0 level +
        (level - fast (path level)) * priceRate slow bias change path graph level) / delta ^ 3) level := by
  apply exchange ((move.smooth _ mem).mono fun _ both => both.1) ((move.equation _ mem).mono fun _ both => both.1)
  have vel := ((contDiff_infty_iff_deriv.mp control.smooth).1 _).hasDerivAt.comp 0 (move.base mem)
  have velFast := ((shape.diff _).hasDerivAt.comp 0 (move.base mem)).const_sub level
  have ne : delta ^ 3 * (bias + 0 * change - slow (graph (0, level))) ≠ 0 := by
    simpa [move.center _ mem] using (mul_pos (pow_pos pos 3) speed).ne'
  apply (velFast.div (((affine_diff bias change).sub vel).const_mul _) ne).congr_deriv
  simp only [move.center _ mem, Pi.sub_apply, zero_mul, add_zero, Function.comp_apply, damping, priceRate]
  field_simp
  ring

end Motion
end LongestPeriod.Outlet
