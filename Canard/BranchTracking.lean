module

public import Canard.BranchFlow

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

def deviation (curve speed : ℝ → ℝ) (eps bias entry : ℝ) (path : ℝ → ℝ) (clock : ℝ) :=
  slope curve eps entry path clock - refSlope curve speed bias (path clock)

def source (curve speed : ℝ → ℝ) (eps bias entry : ℝ) (path : ℝ → ℝ) (clock : ℝ) :=
  -deriv (refSlope curve speed bias) (path clock) * velocity curve speed eps bias entry clock (path clock)

def sourceSize (small large : ℝ) := large * (ceiling small large / small)

def errorSize (small large : ℝ) := 1 + sourceSize small large / decay small large

variable {curve speed path : ℝ → ℝ} {eps bias entry length lo hi small large clock delay : ℝ}

theorem Box.ceiling_pos (box : Box curve speed lo hi small large) : 0 < ceiling small large :=
  add_pos zero_lt_one (inv_pos.mpr box.decay_pos)

theorem Box.error_pos (box : Box curve speed lo hi small large) : 0 < errorSize small large :=
  add_pos zero_lt_one (div_pos (mul_pos box.large_pos (div_pos box.ceiling_pos box.positive)) box.decay_pos)

theorem Box.ref_upper (box : Box curve speed lo hi small large) (tiny : |bias| ≤ small)
    {pos : ℝ} (inside : pos ∈ Icc lo hi) : refSlope curve speed bias pos ≤ large / small :=
  div_le_div₀ box.large_pos.le (box.rates _ tiny _ inside).2 box.positive (box.slopes _ inside).1

theorem velocity_eq (curve speed path : ℝ → ℝ) (eps bias entry clock : ℝ) :
    velocity curve speed eps bias entry clock (path clock) =
      -(slope curve eps entry path clock / (speed (path clock) - bias)) := by
  rw [velocity, slope, gap, div_div, ← neg_div, neg_sub]

theorem Track.deviation_diff (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (mem : clock ∈ Icc 0 length) : HasDerivAt (deviation curve speed eps bias entry path)
      (rate curve speed eps bias path clock * deviation curve speed eps bias entry path clock +
        source curve speed eps bias entry path clock) clock := by
  have inside := track.bounded mem
  have first := (track.gap_diff box.toStrip mem).div_const eps
  have second := (box.toStrip.ref_diff inside bias).differentiableAt.hasDerivAt.comp clock (track.equation _ mem)
  apply (first.fun_sub second).congr_deriv
  have curvePos := box.rises _ inside
  have speedPos := box.speed_pos tiny inside
  simp only [deviation, slope, rate, feedback, source, refSlope]
  field_simp
  ring

theorem Track.source_bound (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (tiny : |bias| ≤ small) (mem : clock ∈ Icc 0 length)
    (bound : |slope curve eps entry path clock| ≤ Branch.ceiling small large) :
    |source curve speed eps bias entry path clock| ≤ sourceSize small large := by
  have inside := track.bounded mem
  rw [source, velocity_eq, abs_mul, abs_neg, abs_neg, abs_div, abs_of_pos (box.speed_pos tiny inside)]
  exact mul_le_mul (box.bend _ tiny _ inside) (div_le_div₀ box.ceiling_pos.le bound box.positive
    (box.rates _ tiny _ inside).1) (div_nonneg (abs_nonneg _) (box.speed_pos tiny inside).le) box.large_pos.le

theorem Box.tracking (box : Box curve speed lo hi small large) (long : 0 < delay) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ small → ∀ entry length path,
      Track curve speed eps bias entry length lo hi path → ∀ clock ∈ Icc delay length,
        |deviation curve speed eps bias entry path clock| ≤ errorSize small large * eps := by
  have half := half_pos long
  filter_upwards [self_mem_nhdsWithin, box.slope_bound half,
    after_layer box.decay_pos half (ceiling small large + large / small)] with eps mem all negligible
  have positive : 0 < eps := mem
  intro bias tiny entry length path track clock inside
  have order : delay / 2 ≤ length := by linarith [inside.1, inside.2]
  have valid := Icc_subset_Icc_left (b := length) half.le
  have initial := left_mem_Icc.mpr order
  have ref := track.bounded (valid initial)
  have bound := all _ tiny _ _ _ track
  have start : |deviation curve speed eps bias entry path (delay / 2)| ≤ ceiling small large + large / small := by
    apply (abs_sub _ _).trans
    rw [abs_of_pos (box.decay_pos.trans_le (box.ref_lower tiny ref))]
    exact add_le_add (bound _ initial) (box.ref_upper tiny ref)
  have result := linear_decay order (div_pos box.decay_pos positive) start
    ((track.rate_continuous box tiny).mono valid) (fun _ here => track.deviation_diff box positive tiny (valid here))
    (fun _ here => track.contraction box positive tiny (valid here))
    (fun _ here => track.source_bound box tiny (valid here) (bound _ here)) clock
      ⟨by linarith [inside.1], inside.2⟩
  apply result.trans
  unfold envelope
  apply (add_le_add_left (negligible (clock - delay / 2) (by linarith [inside.1])) _).trans_eq
  rw [errorSize, div_div_eq_mul_div]
  ring

def moves (small large : ℝ) := decay small large / 2 / large

theorem Box.moves_pos (box : Box curve speed lo hi small large) : 0 < moves small large :=
  div_pos (half_pos box.decay_pos) box.large_pos

theorem Box.negative_velocity (box : Box curve speed lo hi small large) (long : 0 < delay) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ small → ∀ entry length path,
      Track curve speed eps bias entry length lo hi path → ∀ clock ∈ Icc delay length,
        velocity curve speed eps bias entry clock (path clock) ≤ -moves small large := by
  have safe := div_pos (half_pos box.decay_pos) box.error_pos
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds safe), box.tracking long] with eps mem all
  intro bias tiny entry length path track clock inside
  have valid := track.bounded (Icc_subset_Icc_left long.le inside)
  have low := (abs_le.mp (all _ tiny _ _ _ track clock inside)).1
  unfold deviation at low
  have pos : decay small large / 2 ≤ slope curve eps entry path clock := by
    linarith [box.ref_lower tiny valid, (lt_div_iff₀ box.error_pos).mp mem]
  rw [velocity_eq, neg_le_neg_iff]
  exact div_le_div₀ ((half_pos box.decay_pos).le.trans pos) pos (box.speed_pos tiny valid) (box.rates _ tiny _ valid).2

theorem Box.descending (box : Box curve speed lo hi small large) (long : 0 < delay) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ small → ∀ entry length path,
      Track curve speed eps bias entry length lo hi path → StrictAntiOn path (Icc delay length) := by
  filter_upwards [box.negative_velocity long] with eps bound
  intro bias tiny entry length path track
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) (track.continuous.mono (Icc_subset_Icc_left long.le)) ?_
  intro clock mem
  have inside := interior_subset mem
  rw [(track.equation _ (Icc_subset_Icc_left long.le inside)).deriv]
  exact lt_of_le_of_lt (bound _ tiny _ _ _ track _ inside) (neg_neg_of_pos box.moves_pos)

end LongestPeriod.Branch
