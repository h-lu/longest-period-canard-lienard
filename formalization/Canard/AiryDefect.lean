module

public import Canard.AiryTransport

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage
open Airy Inward

def riccatiError (path rate : ℝ → ℝ) (depth : ℝ) := rate depth - depth + trail path depth ^ 2 / 2

def airyRate (depth : ℝ) := depth - trail airyX depth ^ 2 / 2

variable {fast slow path other rate initial : ℝ → ℝ} {fold height lower upper delta bias cap base depth eta size stop decay loss scale : ℝ}

theorem riccati_upper (nonneg : 0 ≤ stop) (positive : 0 < decay) (small : 0 ≤ scale)
    (first : ∀ depth ∈ Icc 0 stop, HasDerivAt (trail path) (rate depth) depth)
    (last : ∀ depth ∈ Icc 0 stop, HasDerivAt (trail other) (initial depth) depth)
    (regular : ContinuousOn rate (Icc 0 stop)) (smooth : ContinuousOn initial (Icc 0 stop))
    (decays : ∀ depth ∈ Icc 0 stop, kernel (backwards path) 0 depth ≤ Real.exp (loss - decay * depth))
    (bounded : ∀ depth ∈ Icc 0 stop, riccatiError other initial depth - riccatiError path rate depth ≤
      scale * (1 + depth) ^ 2) :
    path 0 - other 0 ≤ kernel (backwards path) 0 stop * (trail path stop - trail other stop) +
      scale * momentCost decay loss := by
  let diff := fun depth => trail path depth - trail other depth
  let source := fun depth => rate depth - initial depth + trail path depth * diff depth
  have cont := HasDerivAt.continuousOn first
  have next := HasDerivAt.continuousOn last
  have forcing : ContinuousOn source (Icc 0 stop) := (regular.sub smooth).add (cont.mul (cont.sub next))
  have ode (point : ℝ) (mem : point ∈ Icc 0 stop) :
      HasDerivAt diff (backwards path point * diff point + source point) point := by
    apply ((first _ mem).fun_sub (last _ mem)).congr_deriv
    unfold backwards source
    ring
  have estimate (point : ℝ) (mem : point ∈ Icc 0 stop) : -source point ≤ scale * (1 + point) ^ 2 := by
    apply le_trans _ (bounded point mem)
    unfold source diff riccatiError
    nlinarith only [sq_nonneg (trail path point - trail other point)]
  have result := recover_moment (rate := backwards path) nonneg positive small cont.neg forcing ode decays estimate
  simpa only [diff, trail, neg_zero] using result

theorem airy_error (depth : ℝ) : riccatiError airyX airyRate depth = 0 := by
  unfold riccatiError airyRate
  ring

theorem airy_rate_cont (stop : ℝ) : ContinuousOn airyRate (Icc 0 stop) :=
  continuousOn_id.sub (((airy_trail_cont stop).pow 2).div_const _)

namespace GaugeControl
variable (test : GaugeControl fast slow fold eta delta bias cap base size path)
  (shape : H1 fast fold height) (control : H2 slow fold lower upper)
include test

theorem riccati_error (mem : depth ∈ Icc 0 cap) :
    |riccatiError path (pace fast slow fold delta bias path) depth| ≤ 98 * size * delta * (1 + depth) ^ 2 := by
  have big := le_add_of_nonneg_right (a := (1 : ℝ)) mem.1
  have high : depth ≤ 1 + depth := le_add_of_nonneg_left zero_le_one
  have fee := test.scaled_gap mem big high
  have pos := test.size_pos
  have width := test.strip.pos
  have top := zero_lt_one.trans_le big
  have root := mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr big))
    (by positivity : 0 ≤ 196 * (1 + depth) * (size * delta))
  unfold riccatiError
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp fee, root])

include shape control

theorem above_airy (big : 1 ≤ stop) (early : stop ≤ base) (short : delta * stop ^ 2 ≤ 1)
    (airy : |trail airyX stop| ≤ 3 * √stop) :
    path 0 - airyX 0 ≤ 9 * Real.exp (trailLoss size eta) * Real.exp (-action stop) +
      98 * size * delta * momentCost kappa (trailLoss size eta) := by
  have sub : Icc 0 stop ⊆ Icc 0 cap := Icc_subset_Icc_right (early.trans test.arc.whereAt.2)
  have pos := test.size_pos
  have width := test.strip.pos
  have reg := (test.arc.pace_continuous test.strip.box shape control).mono sub
  have estimate := riccati_upper (initial := airyRate) (zero_le_one.trans big) kappa_pos (by positivity : 0 ≤ 98 * size * delta)
    (fun _ mem => test.arc.trail_diff (sub mem)) (fun _ mem => airy_trail mem.1) reg (airy_rate_cont stop)
    (fun _ mem => test.trail_kernel shape control early short mem) (fun point mem => by
      rw [airy_error, zero_sub]; exact (neg_le_abs _).trans (test.riccati_error (sub mem)))
  exact estimate.trans (add_le_add (test.trail_terminal shape control big early short airy) le_rfl)

theorem below_airy (positive : 0 < decay) (uniform : ∀ level ≤ 0, airyX level ≤ -(2 * decay)) :
    airyX 0 - path 0 ≤ 98 * size * delta * momentCost (2 * decay) 0 := by
  have sub : Icc 0 base ⊆ Icc 0 cap := Icc_subset_Icc_right test.arc.whereAt.2
  have pos := test.size_pos
  have width := test.strip.pos
  have reg := (test.arc.pace_continuous test.strip.box shape control).mono sub
  have estimate := riccati_upper (rate := airyRate) test.arc.whereAt.1 (by positivity : 0 < 2 * decay)
    (by positivity : 0 ≤ 98 * size * delta)
    (fun _ mem => airy_trail mem.1) (fun _ mem => test.arc.trail_diff (sub mem)) (airy_rate_cont base) reg
    (fun _ mem => airy_kernel uniform mem.1) (fun point mem => by
      rw [airy_error, sub_zero]; exact (le_abs_self _).trans (test.riccati_error (sub mem)))
  apply estimate.trans
  apply add_le_of_nonpos_left
  apply mul_nonpos_of_nonneg_of_nonpos (kernel_pos _ _ _).le
  rw [trail, trail, test.arc.initial, sub_zero]
  exact (negative_on_left (neg_nonpos.mpr test.arc.whereAt.1)).le

end GaugeControl
end LongestPeriod.Passage
