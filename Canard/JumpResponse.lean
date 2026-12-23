module

public import Canard.JumpFlow

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod
namespace Jump

variable {fast slow path : ℝ → ℝ} {fold height lower upper start stop eps bias entry : ℝ}
  {channel : Channel fast slow height start stop} {value : Plane}

theorem Segment.zero (segment : Segment channel (0, entry, bias) value) : value = (entry, 0) := by
  obtain ⟨curve, first, last, _, diff⟩ := segment
  have zero (pos : ℝ) (inside : pos ∈ uIcc start stop) : HasDerivAt curve 0 pos := by
    rw [uIcc_of_le channel.order.le] at inside
    apply (diff pos inside).congr_deriv
    ext <;> simp
  have same := intervalIntegral.integral_eq_sub_of_hasDerivAt zero (intervalIntegrable_const)
  rw [last, first, intervalIntegral.integral_zero] at same
  exact sub_eq_zero.mp same.symm

theorem Segment.read (segment : Segment channel (eps, entry, bias) value) (shape : H1 fast fold height)
    (run : channel.Run eps bias entry path) : value = (path stop, eps * integral fast (fun _ => 1) path start stop) := by
  obtain ⟨curve, first, last, bounded, diff⟩ := segment
  let level := fun pos => (curve pos).1
  have levelDiff (pos : ℝ) (inside : pos ∈ Icc start stop) :
      HasDerivAt level (eps * velocity fast slow bias pos (level pos)) pos :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt pos (diff pos inside)
  have begins : level start = path start := (congrArg Prod.fst first).trans run.begins.symm
  have box := channel.regular eps bias
  have eq : EqOn level path (Icc start stop) := fun _ mem => le_antisymm
    (box.compare channel.order.le levelDiff run.equation begins.le bounded run.bounded
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) _ mem)
    (box.compare channel.order.le run.equation levelDiff begins.ge run.bounded bounded
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) _ mem)
  have costDiff (pos : ℝ) (inside : pos ∈ uIcc start stop) :
      HasDerivAt (fun arg => (curve arg).2) (eps * (path pos - fast pos)⁻¹) pos := by
    rw [uIcc_of_le channel.order.le] at inside
    rw [← eq inside]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt pos (diff pos inside)
  have continuous : ContinuousOn (fun pos => eps * (path pos - fast pos)⁻¹) (Icc start stop) :=
    continuousOn_const.mul ((run.continuous.sub shape.smooth.continuous.continuousOn).inv₀
      (fun _ mem => (sub_pos.mpr ((channel.gap _ mem).trans_le (run.bounded mem).1)).ne'))
  rw [← last, integral_time, time, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt costDiff (continuous.intervalIntegrable_of_Icc channel.order.le), first]
  exact Prod.ext (eq (right_mem_Icc.mpr channel.order.le)) (sub_zero _).symm

theorem Channel.derivative (channel : Channel fast slow height start stop) {solve : Params → Plane}
    (smooth : ContDiffAt ℝ ∞ solve (0, height, 0))
    (nearby : ∀ᶠ params in 𝓝 ((0, height, 0) : Params), Segment channel params (solve params)) (gain : ℝ) :
    fderiv ℝ solve (0, height, 0) (0, gain, 0) = (gain, 0) := by
  let lift := fun level : ℝ => ((0, level, 0) : Params)
  have origin : HasDerivAt lift (0, 1, 0) height :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have eq : solve ∘ lift =ᶠ[𝓝 height] fun level => (level, (0 : ℝ)) := by
    filter_upwards [origin.continuousAt.tendsto.eventually nearby] with level seg
    exact seg.zero
  have actual := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt height origin
  have diff := actual.unique (((hasDerivAt_id' height).prodMk (hasDerivAt_const height (0 : ℝ))).congr_of_eventuallyEq eq)
  rw [show ((0, gain, 0) : Params) = gain • ((0, 1, 0) : Params) by simp, map_smul, diff]
  simp

end Jump
namespace Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {route : Route fast slow fold height} {laps : Plane → Lap}

def Route.portAt (route : Route fast slow fold height) (laps : Plane → Lap) (delta label : ℝ) :=
  (laps (delta, label)).jump route.port

def Route.jumpAt (route : Route fast slow fold height) (laps : Plane → Lap) (delta label : ℝ) :=
  route.jumpCost (fun _ => 1) delta (laps (delta, label))

theorem Assembled.jump_response (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) (basis : Airy.Basis) :
    ScaledResponse (route.outScale laps) (route.portAt laps) height (airyGain basis) ∧
    ScaledResponse (route.outScale laps) (route.jumpAt laps) 0 0 := by
  obtain ⟨solve, center, smooth, nearby⟩ := route.channel.chart shape control
  have cube : Tendsto (fun delta : ℝ => delta ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds).pow 3
  have input := (ScaledResponse.const cube (route.outScale laps)).pair
    ((built.physical_exit shape control units basis).pair (built.physical_bias shape control units))
  have mapped := input.map smooth
  rw [center, route.channel.derivative smooth nearby (airyGain basis)] at mapped
  have output : ScaledResponse (route.outScale laps)
      (fun delta label => (route.portAt laps delta label, route.jumpAt laps delta label))
      (height, 0) (airyGain basis, 0) := by
    apply mapped.congr
    filter_upwards [input.approaches.eventually nearby, built.runs] with data seg run
    exact seg.read shape run.jump
  exact ⟨output.fst, output.snd⟩

end Passage
end LongestPeriod
