module

public import Canard.EquatorPulse

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage
open Inward

def localRate (base : ℝ) (rate : ℝ → ℝ) (clock : ℝ) := rate (-localLevel base clock) / √base

def localPulse (fast slow : ℝ → ℝ) (fold delta bias cap base clock : ℝ) :=
  sensitivity fast slow fold delta bias cap base (localLevel base clock) / base

variable {Index : Type*} {along : Filter Index} {fast slow path : ℝ → ℝ}
  {fold height lower upper delta bias cap base eta start stop clock radius : ℝ}
  {deltas biases caps bases samples : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem kernel_local (pos : 0 < base) (rate : ℝ → ℝ) (clock : ℝ) :
    kernel rate base (-localLevel base clock) = Real.exp (∫ point in (0 : ℝ)..clock, localRate base rate point) := by
  have root := Real.sqrt_pos_of_pos pos
  have eq (point : ℝ) : -localLevel base point = base - point / √base := by unfold localLevel; ring
  simp only [kernel, localRate, eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_div rate root.ne', smul_eq_mul,
    zero_div, sub_zero, mul_div_cancel_left₀ _ root.ne', intervalIntegral.integral_symm base]

theorem depth_mem_of_level (mem : clock ∈ Icc (-cap) 0) : -clock ∈ Icc 0 cap :=
  ⟨neg_nonneg.mpr mem.2, neg_le.mp mem.1⟩

theorem Crossing.local_formula (arc : Crossing fast slow fold delta bias cap base path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (valid : base ∈ Ioo 0 cap)
    (here : localLevel base clock ∈ Icc (-cap) 0) :
    localPulse fast slow fold delta bias cap base clock =
      Real.exp (∫ point in (0 : ℝ)..clock, localRate base (responseRate fast slow fold delta bias path) point) /
        driftAt slow fold delta bias path (-localLevel base clock) := by
  have eq := arc.sensitivity_eq box shape control valid (depth_mem_of_level here)
  rw [neg_neg, pulse, kernel_local valid.1] at eq
  rw [localPulse, eq]
  have pos := valid.1
  have good := arc.drift_pos box (depth_mem_of_level here)
  field_simp

namespace Entrance
variable (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
include entrance

theorem moving_path (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (tends : Tendsto samples along (𝓝 clock)) :
    Tendsto (fun idx => localPath (bases idx) (paths idx) (samples idx)) along (𝓝 (Equator.crossing clock)) := by
  have mem : clock ∈ Ioo (-(|clock| + 1)) (|clock| + 1) :=
    ⟨by linarith [neg_le_abs clock], by linarith [le_abs_self clock]⟩
  have pos : 0 < |clock| + 1 := by positivity
  have uniform := entrance.escape.moving_convergence shape control units entrance.solutions (neg_neg_of_pos pos) pos
  exact uniform.tendsto_comp Equator.crossing_continuous.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨tends, tends.eventually (Ioo_mem_nhds mem.1 mem.2)⟩)

theorem moving_offset (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (tends : Tendsto samples along (𝓝 clock)) :
    Tendsto (fun idx => fold + deltas idx * paths idx (localLevel (bases idx) (samples idx))) along (𝓝 fold) := by
  have result := (entrance.escape.widthSmall.mul (entrance.moving_path shape control units tends)).const_add fold
  rw [zero_mul, add_zero] at result
  refine result.congr' ?_
  filter_upwards [entrance.escape.recedes.eventually_gt_atTop 0] with idx pos
  have root := Real.sqrt_pos_of_pos pos
  unfold localPath
  field_simp

theorem moving_drift (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (tends : Tendsto samples along (𝓝 clock)) :
    Tendsto (fun idx => driftAt slow fold (deltas idx) (biases idx) (paths idx)
      (-localLevel (bases idx) (samples idx))) along (𝓝 1) := by
  have result := entrance.escape.biasSmall.sub ((control.smooth.continuous.tendsto fold).comp
    (entrance.moving_offset shape control units tends))
  simpa only [driftAt, inner, speed, neg_neg, Function.comp_apply, zero_sub, units.2] using result

theorem rate_uniform (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (start stop : ℝ) :
    TendstoUniformlyOn (fun idx => localRate (bases idx)
      (responseRate fast slow fold (deltas idx) (biases idx) (paths idx))) Equator.crossing along (Icc start stop) := by
  apply uniform_of_selection isCompact_Icc Equator.crossing_continuous.continuousOn
  intro sub finer _ points _ point _ tends
  have part := entrance.mono finer
  have slopeLimit := ((bend_continuous shape).tendsto fold).comp (part.moving_offset shape control units tends)
  have unit : bend fast fold fold = 1 := by rw [bend, dslope_same, units.1]
  rw [unit] at slopeLimit
  have result := (part.moving_path shape control units tends).mul
    (slopeLimit.div (part.moving_drift shape control units tends) one_ne_zero)
  rw [div_one, mul_one] at result
  refine result.congr fun idx => ?_
  simp only [Pi.div_apply, Function.comp_apply, localPath, localRate, responseRate, neg_neg]
  ring

theorem local_integral (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 < radius) :
    TendstoUniformlyOn (fun idx value => ∫ point in (0 : ℝ)..value,
      localRate (bases idx) (responseRate fast slow fold (deltas idx) (biases idx) (paths idx)) point)
      (fun value => ∫ point in (0 : ℝ)..value, Equator.crossing point) along (Icc (-radius) radius) := by
  apply primitive_uniform pos Equator.crossing_continuous _ (entrance.rate_uniform shape control units _ _)
  filter_upwards [entrance.solutions, entrance.boxes, entrance.escape.windows (-radius) radius] with idx arc box valid
  have cont : Continuous (fun point => -localLevel (bases idx) point) := by unfold localLevel; fun_prop
  exact ((arc.response_continuous box shape control).comp cont.continuousOn
    (fun _ mem => depth_mem_of_level (valid mem))).div_const _

theorem pulse_uniform (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 < radius) :
    TendstoUniformlyOn (fun idx => localPulse fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx))
      Equator.bell along (Icc (-radius) radius) := by
  apply uniform_of_selection isCompact_Icc Equator.bell_continuous.continuousOn
  intro sub finer _ points active point _ tends
  have part := entrance.mono finer
  have prim := intervalIntegral.continuous_primitive (a := (0 : ℝ))
    (fun first last => Equator.crossing_continuous.intervalIntegrable (μ := volume) first last)
  have step := (part.local_integral shape control units pos).tendsto_comp prim.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨tends, active⟩)
  have result := ((Real.continuous_exp.tendsto _).comp step).div (part.moving_drift shape control units tends) one_ne_zero
  rw [Equator.crossing_integral, div_one] at result
  refine result.congr' ?_
  filter_upwards [part.solutions, part.boxes, part.escape.windows (-radius) radius, active,
    part.escape.recedes.eventually_gt_atTop 0, part.escape.room] with idx arc box valid mem big room
  exact (arc.local_formula shape control box ⟨big, by linarith⟩ (valid mem)).symm

end Entrance
end LongestPeriod.Passage
