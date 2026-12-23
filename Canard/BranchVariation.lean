module

public import Canard.BranchTracking

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LongestPeriod.Branch

def primitive (speed : ℝ → ℝ) (bias pos : ℝ) := ∫ coord in (0 : ℝ)..pos, speed coord - bias

def variation (speed : ℝ → ℝ) (bias : ℝ) (path other : ℝ → ℝ) (clock : ℝ) :=
  primitive speed bias (path clock) - primitive speed bias (other clock)

def multiplier (curve speed : ℝ → ℝ) (eps bias : ℝ) (path other : ℝ → ℝ) (clock : ℝ) :=
  -(dslope curve (other clock) (path clock) / dslope (primitive speed bias) (other clock) (path clock) / eps)

def input (curve speed : ℝ → ℝ) (eps bias target entry level : ℝ) (other : ℝ → ℝ) (clock : ℝ) :=
  (entry - level) / eps + (bias - target) * velocity curve speed eps target level clock (other clock)

variable {curve speed path other : ℝ → ℝ} {eps bias target entry level length lo hi small large clock : ℝ}

theorem secant_bounds {func : ℝ → ℝ} (diff : Differentiable ℝ func)
    (bound : ∀ pos ∈ Icc lo hi, deriv func pos ∈ Icc small large)
    {start stop : ℝ} (first : start ∈ Icc lo hi) (last : stop ∈ Icc lo hi) :
    dslope func start stop ∈ Icc small large := by
  have inc {start stop : ℝ} (one : start ∈ Icc lo hi) (two : stop ∈ Icc lo hi) (order : start < stop) :
      _root_.slope func start stop ∈ Icc small large := by
    obtain ⟨point, inside, eq⟩ := exists_deriv_eq_slope' func order diff.continuous.continuousOn diff.differentiableOn
    exact eq ▸ bound point (Icc_subset_Icc one.1 two.2 (Ioo_subset_Icc_self inside))
  rcases lt_trichotomy start stop with before | rfl | after
  · rw [dslope_of_ne _ before.ne']
    exact inc first last before
  · rw [dslope_same]
    exact bound _ first
  · rw [dslope_of_ne _ after.ne, slope_comm]
    exact inc last first after

theorem primitive_diff (regular : Continuous speed) (bias pos : ℝ) :
    HasDerivAt (primitive speed bias) (speed pos - bias) pos := by
  have cont := regular.sub continuous_const (g := fun _ => bias)
  exact intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
    (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt

theorem primitive_smooth (regular : ContDiff ℝ ∞ speed) (bias : ℝ) : ContDiff ℝ ∞ (primitive speed bias) := by
  have diff := primitive_diff regular.continuous bias
  refine contDiff_infty_iff_deriv.mpr ⟨fun pos => (diff pos).differentiableAt, ?_⟩
  rw [show deriv (primitive speed bias) = fun pos => speed pos - bias from funext fun pos => (diff pos).deriv]
  fun_prop

theorem Box.primitive_bounds (box : Box curve speed lo hi small large) (tiny : |bias| ≤ small)
    {start stop : ℝ} (one : start ∈ Icc lo hi) (two : stop ∈ Icc lo hi) :
    dslope (primitive speed bias) start stop ∈ Icc small large := by
  have diff := primitive_diff box.regular.continuous bias
  exact secant_bounds (fun pos => (diff pos).differentiableAt)
    (fun pos mem => by rw [(diff pos).deriv]; exact box.rates _ tiny pos mem) one two

theorem Box.variation_bounds (box : Box curve speed lo hi small large) (tiny : |bias| ≤ small)
    (one : path clock ∈ Icc lo hi) (two : other clock ∈ Icc lo hi) :
    |variation speed bias path other clock| ∈ Icc (small * |path clock - other clock|)
      (large * |path clock - other clock|) := by
  have bounds := box.primitive_bounds tiny two one
  rw [variation, ← chord_mul, abs_mul, abs_of_pos (box.positive.trans_le bounds.1), mul_comm _ (dslope _ _ _)]
  exact ⟨mul_le_mul_of_nonneg_right bounds.1 (abs_nonneg _), mul_le_mul_of_nonneg_right bounds.2 (abs_nonneg _)⟩

theorem Track.multiplier_continuous (track : Track curve speed eps bias entry length lo hi path)
    (second : Track curve speed eps target level length lo hi other)
    (box : Box curve speed lo hi small large) (tiny : |bias| ≤ small) :
    ContinuousOn (multiplier curve speed eps bias path other) (Icc 0 length) := by
  have params := second.continuous.prodMk track.continuous
  have first := (smooth_chord box.smooth).continuous.comp_continuousOn params
  have last := (smooth_chord (primitive_smooth box.regular bias)).continuous.comp_continuousOn params
  exact ((first.div₀ last (fun _ mem => (box.positive.trans_le
    (box.primitive_bounds tiny (second.bounded mem) (track.bounded mem)).1).ne')).div_const eps).neg

theorem Track.multiplier_le (track : Track curve speed eps bias entry length lo hi path)
    (second : Track curve speed eps target level length lo hi other)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (mem : clock ∈ Icc 0 length) : multiplier curve speed eps bias path other clock ≤ -(decay small large / eps) := by
  have top := secant_bounds box.toStrip.diff box.slopes (second.bounded mem) (track.bounded mem)
  have bottom := box.primitive_bounds tiny (second.bounded mem) (track.bounded mem)
  exact neg_le_neg (div_le_div_of_nonneg_right (div_le_div₀ (box.positive.le.trans top.1) top.1
    (box.positive.trans_le bottom.1) bottom.2) positive.le)

theorem Track.variation_diff (track : Track curve speed eps bias entry length lo hi path)
    (second : Track curve speed eps target level length lo hi other)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (near : |target| ≤ small) (mem : clock ∈ Icc 0 length) :
    HasDerivAt (variation speed bias path other) (multiplier curve speed eps bias path other clock *
      variation speed bias path other clock + input curve speed eps bias target entry level other clock) clock := by
  have diff := primitive_diff box.regular.continuous bias
  apply (((diff _).comp clock (track.equation _ mem)).fun_sub ((diff _).comp clock
    (second.equation _ mem))).congr_deriv
  have nonzero := (box.positive.trans_le (box.primitive_bounds tiny (second.bounded mem) (track.bounded mem)).1).ne'
  have eq : multiplier curve speed eps bias path other clock * variation speed bias path other clock =
      -(curve (path clock) - curve (other clock)) / eps := by
    rw [multiplier, variation, ← chord_mul (primitive speed bias), ← chord_mul curve]
    field_simp
  have one := box.speed_pos tiny (track.bounded mem)
  have two := box.speed_pos near (second.bounded mem)
  rw [eq]
  simp only [input, velocity]
  field_simp
  ring

end LongestPeriod.Branch
