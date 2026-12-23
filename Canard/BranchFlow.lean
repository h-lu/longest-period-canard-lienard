module

public import Canard.BranchBox
public import Canard.CentralBand

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

def gap (curve : ℝ → ℝ) (entry : ℝ) (path : ℝ → ℝ) (clock : ℝ) := curve (path clock) - (entry - clock)

def slope (curve : ℝ → ℝ) (eps entry : ℝ) (path : ℝ → ℝ) (clock : ℝ) := gap curve entry path clock / eps

def rate (curve speed : ℝ → ℝ) (eps bias : ℝ) (path : ℝ → ℝ) (clock : ℝ) :=
  -(feedback curve speed bias (path clock) / eps)

structure Track (curve speed : ℝ → ℝ) (eps bias entry length lo hi : ℝ) (path : ℝ → ℝ) : Prop where
  length_nonneg : 0 ≤ length
  floor : curve lo ≤ entry - length
  ceiling : entry ≤ curve hi
  bounded : MapsTo path (Icc 0 length) (Icc lo hi)
  equation : ∀ clock ∈ Icc 0 length, HasDerivAt path (velocity curve speed eps bias entry clock (path clock)) clock

variable {curve speed path other : ℝ → ℝ} {eps bias entry length lo hi small large initial clock : ℝ}

theorem Box.track (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (order : 0 ≤ length) (floor : curve lo ≤ entry - length) (ceiling : entry ≤ curve hi)
    (start : initial ∈ Icc lo hi) :
    ∃ path, Track curve speed eps bias entry length lo hi path ∧ path 0 = initial := by
  have atLo := left_mem_Icc.mpr box.order.le
  have atHi := right_mem_Icc.mpr box.order.le
  obtain ⟨path, first, eq, valid⟩ := (box.velocity_regular positive tiny entry length).trapped_solution
    (left := fun _ => lo) (right := fun _ => hi) (leftRate := fun _ => 0) (rightRate := fun _ => 0)
    order box.order.le (fun time _ => hasDerivAt_const time lo) (fun time _ => hasDerivAt_const time hi)
    start (fun _ _ => atLo) (fun _ _ => atHi)
    (fun time mem => div_nonneg (by linarith [mem.2]) (mul_pos positive (box.speed_pos tiny atLo)).le)
    (fun time mem => div_nonpos_of_nonpos_of_nonneg (by linarith [mem.1])
      (mul_pos positive (box.speed_pos tiny atHi)).le)
  exact ⟨path, ⟨order, floor, ceiling, valid, eq⟩, first⟩

theorem Track.continuous (track : Track curve speed eps bias entry length lo hi path) :
    ContinuousOn path (Icc 0 length) := HasDerivAt.continuousOn track.equation

theorem Track.le (track : Track curve speed eps bias entry length lo hi path)
    (second : Track curve speed eps bias entry length lo hi other)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (initialOrder : path 0 ≤ other 0) : ∀ clock ∈ Icc 0 length, path clock ≤ other clock :=
  (box.velocity_regular positive tiny entry length).compare track.length_nonneg track.equation second.equation
    initialOrder track.bounded second.bounded (fun _ _ => le_rfl) (fun _ _ => le_rfl)

theorem Track.unique (track : Track curve speed eps bias entry length lo hi path)
    (second : Track curve speed eps bias entry length lo hi other)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (same : path 0 = other 0) : EqOn path other (Icc 0 length) := fun _ mem =>
  (track.le second box positive tiny same.le _ mem).antisymm (second.le track box positive tiny same.ge _ mem)

theorem Track.restrict (track : Track curve speed eps bias entry length lo hi path)
    (member : clock ∈ Icc 0 length) : Track curve speed eps bias entry clock lo hi path :=
  ⟨member.1, track.floor.trans (sub_le_sub_left member.2 _), track.ceiling,
    track.bounded.mono_left (Icc_subset_Icc_right member.2), fun _ mem =>
      track.equation _ (Icc_subset_Icc_right member.2 mem)⟩

theorem Track.gap_bound (track : Track curve speed eps bias entry length lo hi path)
    (strip : Strip curve speed lo hi) (mem : clock ∈ Icc 0 length) :
    |gap curve entry path clock| ≤ curve hi - curve lo := by
  have range := track.bounded mem
  have above := strip.mono.monotoneOn (left_mem_Icc.mpr strip.order.le) range range.1
  have below := strip.mono.monotoneOn range (right_mem_Icc.mpr strip.order.le) range.2
  rw [gap, abs_le]
  constructor <;> linarith [mem.1, mem.2, track.floor, track.ceiling]

theorem Track.rate_continuous (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (tiny : |bias| ≤ small) :
    ContinuousOn (rate curve speed eps bias path) (Icc 0 length) := by
  have first := (contDiff_infty_iff_deriv.mp box.smooth).2.continuous
  have second := box.regular.continuous
  have cont := track.continuous
  unfold rate feedback
  refine ContinuousOn.neg (ContinuousOn.div_const (ContinuousOn.div₀ (by fun_prop) (by fun_prop) ?_) _)
  exact fun _ mem => (box.speed_pos tiny (track.bounded mem)).ne'

theorem Track.gap_diff (track : Track curve speed eps bias entry length lo hi path)
    (strip : Strip curve speed lo hi) (mem : clock ∈ Icc 0 length) :
    HasDerivAt (gap curve entry path) (rate curve speed eps bias path clock * gap curve entry path clock + 1) clock := by
  have first := (strip.diff _).hasDerivAt.comp clock (track.equation _ mem)
  apply (first.fun_sub ((hasDerivAt_id' clock).const_sub entry)).congr_deriv
  simp only [velocity, rate, feedback, gap, div_eq_mul_inv, mul_inv]
  ring

theorem Track.contraction (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (mem : clock ∈ Icc 0 length) : rate curve speed eps bias path clock ≤ -(decay small large / eps) :=
  neg_le_neg (div_le_div_of_nonneg_right (box.feedback_lower tiny (track.bounded mem)) positive.le)

theorem Track.decays (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (mem : clock ∈ Icc 0 length) :
    |gap curve entry path clock| ≤ |gap curve entry path 0| * Real.exp (-(decay small large / eps * clock)) +
      eps / decay small large := by
  have result := linear_decay (source := fun _ => 1) (error := 1) track.length_nonneg
    (div_pos box.decay_pos positive) (le_refl |gap curve entry path 0|) (track.rate_continuous box tiny)
    (fun _ inside => track.gap_diff box.toStrip inside) (fun _ inside => track.contraction box positive tiny inside)
    (fun _ _ => abs_one.le) _ mem
  simpa only [envelope, sub_zero, one_div, inv_div] using result

theorem after_layer {delay contraction : ℝ} (positive : 0 < contraction) (long : 0 < delay) (size : ℝ) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ clock ≥ delay, size * Real.exp (-(contraction / eps * clock)) ≤ eps := by
  have flat := (Central.exp_flat (mul_pos positive long) 1).const_mul |size|
  rw [mul_zero] at flat
  filter_upwards [self_mem_nhdsWithin, flat.eventually (gt_mem_nhds zero_lt_one)] with eps mem tiny
  have pos : 0 < eps := mem
  intro clock after
  rw [pow_one, ← mul_div_assoc, div_lt_one pos] at tiny
  apply le_trans _ tiny.le
  refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (abs_nonneg _)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left after (div_pos positive pos).le

def ceiling (small large : ℝ) := 1 + (decay small large)⁻¹

theorem Box.slope_bound (box : Box curve speed lo hi small large) {delay : ℝ} (long : 0 < delay) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ small → ∀ entry length path,
      Track curve speed eps bias entry length lo hi path → ∀ clock ∈ Icc delay length,
        |slope curve eps entry path clock| ≤ ceiling small large := by
  filter_upwards [self_mem_nhdsWithin, after_layer box.decay_pos long (curve hi - curve lo)] with eps mem negligible
  have positive : 0 < eps := mem
  intro bias tiny entry length path track clock inside
  have full := Icc_subset_Icc_left long.le inside
  have short := track.decays box positive tiny full
  have edge := track.gap_bound box.toStrip (left_mem_Icc.mpr track.length_nonneg)
  have bound := (mul_le_mul_of_nonneg_right edge (Real.exp_pos _).le).trans (negligible _ inside.1)
  rw [slope, abs_div, abs_of_pos positive, div_le_iff₀ positive, ceiling]
  apply short.trans
  apply (add_le_add_left bound _).trans_eq
  ring

end LongestPeriod.Branch
