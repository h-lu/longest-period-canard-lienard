module

public import Canard.PhysicalResponse

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Jump
open Driven

abbrev Params := ℝ × Plane

def line (start stop : ℝ) : Signal ℝ := ⟨fun arg => start + (stop - start) * arg, by fun_prop⟩

def clock (start stop pos : ℝ) := (pos - start) / (stop - start)

def jumpField (fast slow : ℝ → ℝ) (start stop : ℝ) (point : Plane × ℝ × Plane) : Plane :=
  let factor := point.1.1 * (stop - start)
  (factor * velocity fast slow point.1.2 point.2.1 point.2.2.1,
    factor * (point.2.2.1 - fast point.2.1)⁻¹)

def init (start stop : ℝ) (params : Params) : Data Plane ℝ Plane :=
  ((params.1, params.2.2), line start stop, params.2.1, 0)

variable {fast slow path other : ℝ → ℝ} {fold height lower upper start stop eps bias entry pos : ℝ}
  {channel : Channel fast slow height start stop}

def Channel.tube (channel : Channel fast slow height start stop) : Set (Plane × ℝ × Plane) :=
  {point | fast point.2.1 < point.2.2.1 ∧ point.2.2.1 ∈ Ioo (height - channel.margin) (height + channel.margin)}

theorem line_mem (order : start < stop) (arg : Window) : line start stop arg ∈ Icc start stop := by
  change start + (stop - start) * arg ∈ Icc start stop
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr order.le) arg.2.1),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr order.le) arg.2.2]⟩

theorem clock_mem (order : start < stop) (inside : pos ∈ Icc start stop) : clock start stop pos ∈ Window :=
  ⟨div_nonneg (sub_nonneg.mpr inside.1) (sub_nonneg.mpr order.le),
    (div_le_one (sub_pos.mpr order)).mpr (sub_le_sub inside.2 le_rfl)⟩

theorem line_clock (order : start < stop) (inside : pos ∈ Icc start stop) :
    line start stop (clamp (clock start stop pos)) = pos := by
  change start + (stop - start) * (clamp (clock start stop pos) : ℝ) = pos
  rw [clamp_mem (clock_mem order inside), clock, mul_div_cancel₀ _ (sub_pos.mpr order).ne']
  ring

theorem clock_diff (start stop pos : ℝ) : HasDerivAt (clock start stop) (1 / (stop - start)) pos :=
  ((hasDerivAt_id' pos).sub_const start).div_const _

theorem Channel.tube_open (channel : Channel fast slow height start stop) (shape : H1 fast fold height) :
    IsOpen channel.tube :=
  (isOpen_lt (shape.smooth.continuous.comp continuous_snd.fst) continuous_snd.snd.fst).inter
    (isOpen_Ioo.preimage continuous_snd.snd.fst)

theorem Channel.smooth (channel : Channel fast slow height start stop) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) : ContDiffOn ℝ ∞ (jumpField fast slow start stop) channel.tube := by
  have one := shape.smooth
  have two := control.smooth
  unfold jumpField velocity
  refine ContDiffOn.prodMk (ContDiffOn.mul ?_ (ContDiffOn.fun_div ?_ ?_ ?_))
    (ContDiffOn.mul ?_ (ContDiffOn.inv ?_ ?_))
  all_goals first | fun_prop | exact fun _ mem => (sub_pos.mpr mem.1).ne'

theorem Channel.reference (channel : Channel fast slow height start stop) :
    Curve (jumpField fast slow start stop) channel.tube (init start stop (0, height, 0))
      (fun _ => (height, 0)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro time _
    have below := channel.gap _ (line_mem channel.order (clamp time))
    have deep := sub_lt_self height channel.positive
    exact ⟨below.trans deep, deep, lt_add_of_pos_right _ channel.positive⟩
  · intro time _
    apply (hasDerivAt_const time ((height, 0) : Plane)).congr_deriv
    simp [jumpField, init]
    rfl

def Segment (channel : Channel fast slow height start stop) (params : Params) (result : Plane) : Prop :=
  ∃ curve : ℝ → Plane, curve start = (params.2.1, 0) ∧ curve stop = result ∧
    (∀ pos ∈ Icc start stop, (curve pos).1 ∈ band height channel.margin) ∧
    ∀ pos ∈ Icc start stop, HasDerivAt curve
      (params.1 * velocity fast slow params.2.2 pos (curve pos).1, params.1 * ((curve pos).1 - fast pos)⁻¹) pos

theorem Channel.translate {curve : ℝ → Plane} {params : Params}
    (solution : Curve (jumpField fast slow start stop) channel.tube (init start stop params) curve) :
    Segment channel params (curve 1) := by
  have pos := sub_pos.mpr channel.order
  refine ⟨curve ∘ clock start stop, ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, clock, sub_self, zero_div, solution.start, init]
  · simp only [Function.comp_apply, clock, div_self pos.ne']
  · exact fun arg mem => Ioo_subset_Icc_self (solution.inside _ (clock_mem channel.order mem)).2
  intro arg mem
  apply ((solution.diff _ (clock_mem channel.order mem)).scomp arg (clock_diff start stop arg)).congr_deriv
  simp only [jumpField, init, line_clock channel.order mem, Function.comp_apply, Prod.smul_mk, smul_eq_mul]
  ext <;> dsimp only <;> field_simp

theorem Channel.chart (channel : Channel fast slow height start stop) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) :
    ∃ solve : Params → Plane, solve (0, height, 0) = (height, 0) ∧ ContDiffAt ℝ ∞ solve (0, height, 0) ∧
      ∀ᶠ params in 𝓝 ((0, height, 0) : Params), Segment channel params (solve params) := by
  obtain ⟨terminal, center, smooth, nearby⟩ := Driven.endpoint (channel.tube_open shape)
    (channel.smooth shape control) channel.reference
  have lift : ContDiffAt ℝ ∞ (init start stop) (0, height, 0) := by unfold init; fun_prop
  refine ⟨terminal ∘ init start stop, center, smooth.comp (f := init start stop) _ lift, ?_⟩
  filter_upwards [lift.continuousAt.tendsto.eventually nearby] with params valid
  obtain ⟨curve, solution, eq⟩ := valid
  rw [Function.comp_apply, eq]
  exact Channel.translate solution

end LongestPeriod.Jump
