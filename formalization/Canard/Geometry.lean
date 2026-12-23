module

public import Canard.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff
namespace LongestPeriod

structure H1 (fast : ℝ → ℝ) (fold height : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ fast
  negative : fold < 0
  positive : 0 < height
  bottom : fast 0 = 0
  top : fast fold = height
  stationary : ∀ pos, deriv fast pos = 0 ↔ pos = fold ∨ pos = 0
  concave : deriv (deriv fast) fold < 0
  convex : 0 < deriv (deriv fast) 0
  leftEnd : Tendsto fast atBot atBot
  rightEnd : Tendsto fast atTop atTop

structure H2 (slow : ℝ → ℝ) (fold lower upper : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ slow
  lowerNeg : lower < 0
  upperPos : 0 < upper
  zero : slow 0 = 0
  root : ∀ bias ∈ Icc lower upper, ∃ center, fold < center ∧ 0 < deriv slow center ∧
    ∀ pos, slow pos = bias ↔ pos = center

def Normalized (fast slow : ℝ → ℝ) (fold : ℝ) : Prop :=
  -deriv (deriv fast) fold = 1 ∧ -slow fold = 1

def left (fast : ℝ → ℝ) (fold : ℝ) := Function.invFunOn fast (Iic fold)

def middle (fast : ℝ → ℝ) (fold : ℝ) := Function.invFunOn fast (Icc fold 0)

def right (fast : ℝ → ℝ) := Function.invFunOn fast (Ici 0)

def gamma (fast : ℝ → ℝ) (fold height : ℝ) : Set Plane :=
  (fun pos => (pos, fast pos)) '' Icc fold (right fast height) ∪
    Icc fold (right fast height) ×ˢ {height}

def density (slow : ℝ → ℝ) (bias pos : ℝ) : ℝ := (bias - slow pos)⁻¹

def divided (fast slow : ℝ → ℝ) (fold height drop : ℝ) : ℝ :=
  let mid := middle fast fold (height - drop)
  let outer := left fast fold (height - drop)
  (density slow 0 mid - density slow 0 outer) / (mid - outer)

def FiniteOrder (fast slow : ℝ → ℝ) (fold height : ℝ) (order : ℕ) (coeff : ℝ) : Prop :=
  coeff ≠ 0 ∧ (fun drop => divided fast slow fold height drop - coeff * drop ^ order)
    =O[𝓝[>] (0 : ℝ)] (fun drop => drop ^ (order + 1))

def slowTime (fast slow : ℝ → ℝ) (fold height : ℝ) : ℝ :=
  ∫ level in (0 : ℝ)..height,
    density slow 0 (middle fast fold level) - density slow 0 (right fast level)

def loss (fast slow : ℝ → ℝ) (fold height start : ℝ) : ℝ :=
  ∫ level in start..height,
    density slow 0 (middle fast fold level) - density slow 0 (left fast fold level)

def relaxation (fast slow : ℝ → ℝ) (fold height bias : ℝ) : ℝ :=
  ∫ level in (0 : ℝ)..height,
    density slow bias (left fast fold level) - density slow bias (right fast level)

def Gaps (fast slow : ℝ → ℝ) (fold height lower : ℝ) : Prop :=
  (∀ start ∈ Ico 0 height, 0 < loss fast slow fold height start) ∧
    relaxation fast slow fold height lower < slowTime fast slow fold height

structure LocalData (fast slow : ℝ → ℝ) (fold height lower upper : ℝ)
    (order : ℕ) (coeff : ℝ) : Prop where
  shape : H1 fast fold height
  bias : H2 slow fold lower upper
  units : Normalized fast slow fold
  finite : FiniteOrder fast slow fold height order coeff
  positive : 0 < coeff

variable {fast slow : ℝ → ℝ} {fold height level pos lower upper : ℝ}

theorem H1.diff (shape : H1 fast fold height) : Differentiable ℝ fast :=
  (contDiff_infty_iff_deriv.mp shape.smooth).1

theorem H1.left_witness (shape : H1 fast fold height) : ∃ far < fold, fast far < 0 :=
  ((eventually_lt_atBot fold).and (shape.leftEnd.eventually (eventually_lt_atBot 0))).exists

theorem H1.right_witness (shape : H1 fast fold height) : ∃ far > 0, height < fast far :=
  ((eventually_gt_atTop 0).and (shape.rightEnd.eventually (eventually_gt_atTop height))).exists

theorem H1.left_sign (shape : H1 fast fold height) (inside : pos < fold) : 0 < deriv fast pos := by
  obtain ⟨far, before, below⟩ := shape.left_witness
  obtain ⟨point, member, slope⟩ := exists_deriv_eq_slope fast before
    shape.smooth.continuous.continuousOn shape.diff.differentiableOn
  have positive : 0 < deriv fast point := by
    rw [slope, shape.top]
    exact div_pos (sub_pos.mpr (below.trans shape.positive)) (sub_pos.mpr before)
  by_contra! nonpos
  obtain ⟨zero, smaller, vanishes⟩ := (isPreconnected_Iio (a := fold)).intermediate_value
    inside member.2 (shape.smooth.continuous_deriv (by simp)).continuousOn ⟨nonpos, positive.le⟩
  have : zero < fold := smaller
  rcases (shape.stationary zero).mp vanishes with eq | eq <;> linarith [shape.negative]

theorem H1.mid_sign (shape : H1 fast fold height) (inside : pos ∈ Ioo fold 0) :
    deriv fast pos < 0 := by
  obtain ⟨point, member, slope⟩ := exists_deriv_eq_slope fast shape.negative
    shape.smooth.continuous.continuousOn shape.diff.differentiableOn
  have negative : deriv fast point < 0 := by
    rw [slope, shape.top, shape.bottom]
    exact div_neg_of_neg_of_pos (sub_neg.mpr shape.positive) (sub_pos.mpr shape.negative)
  by_contra! nonneg
  obtain ⟨zero, bounds, vanishes⟩ := isPreconnected_Ioo.intermediate_value member inside
    (shape.smooth.continuous_deriv (by simp)).continuousOn ⟨negative.le, nonneg⟩
  rcases (shape.stationary zero).mp vanishes with eq | eq <;> linarith [bounds.1, bounds.2]

theorem H1.right_sign (shape : H1 fast fold height) (inside : 0 < pos) : 0 < deriv fast pos := by
  obtain ⟨far, after, above⟩ := shape.right_witness
  obtain ⟨point, member, slope⟩ := exists_deriv_eq_slope fast after
    shape.smooth.continuous.continuousOn shape.diff.differentiableOn
  have positive : 0 < deriv fast point := by
    rw [slope, shape.bottom]
    exact div_pos (sub_pos.mpr (shape.positive.trans above)) (sub_pos.mpr after)
  by_contra! nonpos
  obtain ⟨zero, greater, vanishes⟩ := (isPreconnected_Ioi (a := (0 : ℝ))).intermediate_value
    inside member.1 (shape.smooth.continuous_deriv (by simp)).continuousOn ⟨nonpos, positive.le⟩
  have : 0 < zero := greater
  rcases (shape.stationary zero).mp vanishes with eq | eq <;> linarith [shape.negative]

theorem H1.left_mono (shape : H1 fast fold height) : StrictMonoOn fast (Iic fold) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) shape.smooth.continuous.continuousOn
    (by rw [interior_Iic]; exact fun _ member => shape.left_sign member)

theorem H1.mid_anti (shape : H1 fast fold height) : StrictAntiOn fast (Icc fold 0) :=
  strictAntiOn_of_deriv_neg (convex_Icc ..) shape.smooth.continuous.continuousOn
    (by rw [interior_Icc]; exact fun _ member => shape.mid_sign member)

theorem H1.right_mono (shape : H1 fast fold height) : StrictMonoOn fast (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) shape.smooth.continuous.continuousOn
    (by rw [interior_Ici]; exact fun _ member => shape.right_sign member)

theorem H1.left_spec (shape : H1 fast fold height) (member : level ∈ Icc 0 height) :
    left fast fold level ≤ fold ∧ fast (left fast fold level) = level := by
  obtain ⟨far, before, below⟩ := shape.left_witness
  obtain ⟨point, bounds, value⟩ := intermediate_value_Icc before.le
    shape.smooth.continuous.continuousOn (show level ∈ Icc (fast far) (fast fold) by
      rw [shape.top]; exact ⟨below.le.trans member.1, member.2⟩)
  exact Function.invFunOn_pos (s := Iic fold) ⟨point, bounds.2, value⟩

theorem H1.middle_spec (shape : H1 fast fold height) (member : level ∈ Icc 0 height) :
    middle fast fold level ∈ Icc fold 0 ∧ fast (middle fast fold level) = level := by
  apply Function.invFunOn_pos
  apply intermediate_value_Icc' shape.negative.le shape.smooth.continuous.continuousOn
  rwa [shape.bottom, shape.top]

theorem H1.right_spec (shape : H1 fast fold height) (member : level ∈ Icc 0 height) :
    0 ≤ right fast level ∧ fast (right fast level) = level := by
  obtain ⟨far, after, above⟩ := shape.right_witness
  obtain ⟨point, bounds, value⟩ := intermediate_value_Icc after.le
    shape.smooth.continuous.continuousOn (show level ∈ Icc (fast 0) (fast far) by
      rw [shape.bottom]; exact ⟨member.1, member.2.trans above.le⟩)
  exact Function.invFunOn_pos (s := Ici (0 : ℝ)) ⟨point, bounds.1, value⟩

theorem H1.interior (shape : H1 fast fold height) (member : level ∈ Ioo 0 height) :
    left fast fold level < fold ∧ middle fast fold level ∈ Ioo fold 0 ∧ 0 < right fast level := by
  obtain ⟨leftBound, leftEq⟩ := shape.left_spec (Ioo_subset_Icc_self member)
  obtain ⟨midBound, midEq⟩ := shape.middle_spec (Ioo_subset_Icc_self member)
  obtain ⟨rightBound, rightEq⟩ := shape.right_spec (Ioo_subset_Icc_self member)
  refine ⟨leftBound.lt_of_ne ?_, ⟨midBound.1.lt_of_ne ?_, midBound.2.lt_of_ne ?_⟩,
    rightBound.lt_of_ne ?_⟩
  · intro eq; rw [eq, shape.top] at leftEq; exact member.2.ne leftEq.symm
  · intro eq; rw [← eq, shape.top] at midEq; exact member.2.ne midEq.symm
  · intro eq; rw [eq, shape.bottom] at midEq; exact member.1.ne midEq
  · intro eq; rw [← eq, shape.bottom] at rightEq; exact member.1.ne rightEq

theorem H1.left_inverse (shape : H1 fast fold height) (inside : pos ≤ fold) :
    left fast fold (fast pos) = pos := shape.left_mono.injOn.leftInvOn_invFunOn inside

theorem H1.mid_inverse (shape : H1 fast fold height) (inside : pos ∈ Icc fold 0) :
    middle fast fold (fast pos) = pos := shape.mid_anti.injOn.leftInvOn_invFunOn inside

theorem H1.right_inverse (shape : H1 fast fold height) (inside : 0 ≤ pos) :
    right fast (fast pos) = pos := shape.right_mono.injOn.leftInvOn_invFunOn inside

theorem H1.right_pos (shape : H1 fast fold height) : 0 < right fast height := by
  obtain ⟨nonneg, value⟩ := shape.right_spec (right_mem_Icc.mpr shape.positive.le)
  refine nonneg.lt_of_ne fun equal => ?_
  rw [← equal, shape.bottom] at value
  exact shape.positive.ne value

theorem H1.gamma_compact (shape : H1 fast fold height) : IsCompact (gamma fast fold height) :=
  (isCompact_Icc.image (continuous_id.prodMk shape.smooth.continuous)).union
    (isCompact_Icc.prod isCompact_singleton)

theorem H1.gamma_nonempty (shape : H1 fast fold height) : (gamma fast fold height).Nonempty :=
  ⟨(fold, height), Or.inr ⟨⟨le_rfl, (shape.negative.trans shape.right_pos).le⟩, rfl⟩⟩

theorem continuous_branch {inverse : ℝ → ℝ} {domain target : Set ℝ}
    (compact : IsCompact domain) (regular : Continuous fast) (inj : InjOn fast domain)
    (maps : MapsTo inverse target domain) (sectionEq : ∀ value ∈ target, fast (inverse value) = value) :
    ContinuousOn inverse target := by
  let _ : CompactSpace domain := isCompact_iff_compactSpace.mp compact
  let restricted := fun point : domain => fast point
  have continuous : Continuous restricted := regular.comp continuous_subtype_val
  have embedding := (continuous.isClosedEmbedding
    (fun first second same => Subtype.ext (inj first.property second.property same))).isEmbedding
  let back := fun value : target => (⟨inverse value, maps value.property⟩ : domain)
  have identity : restricted ∘ back = (Subtype.val : target → ℝ) :=
    funext fun value => sectionEq value value.property
  have contBack : Continuous back := embedding.continuous_iff.mpr (by
    rw [identity]; exact continuous_subtype_val)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp contBack)

theorem H1.left_continuous (shape : H1 fast fold height) :
    ContinuousOn (left fast fold) (Icc 0 height) := by
  obtain ⟨far, before, below⟩ := shape.left_witness
  apply continuous_branch (domain := Icc far fold) isCompact_Icc shape.smooth.continuous
    (shape.left_mono.injOn.mono Icc_subset_Iic_self) _ (fun _ member => (shape.left_spec member).2)
  intro level member
  obtain ⟨smaller, value⟩ := shape.left_spec member
  exact ⟨(shape.left_mono.lt_iff_lt before.le smaller).mp
    (by rw [value]; exact below.trans_le member.1) |>.le, smaller⟩

theorem H1.mid_continuous (shape : H1 fast fold height) :
    ContinuousOn (middle fast fold) (Icc 0 height) :=
  continuous_branch isCompact_Icc shape.smooth.continuous shape.mid_anti.injOn
    (fun _ member => (shape.middle_spec member).1) (fun _ member => (shape.middle_spec member).2)

theorem H1.right_continuous (shape : H1 fast fold height) :
    ContinuousOn (right fast) (Icc 0 height) := by
  obtain ⟨far, after, above⟩ := shape.right_witness
  apply continuous_branch (domain := Icc 0 far) isCompact_Icc shape.smooth.continuous
    (shape.right_mono.injOn.mono Icc_subset_Ici_self) _ (fun _ member => (shape.right_spec member).2)
  intro level member
  obtain ⟨greater, value⟩ := shape.right_spec member
  exact ⟨greater, ((shape.right_mono.lt_iff_lt greater after.le).mp
    (by rw [value]; exact member.2.trans_lt above)).le⟩

theorem H2.sign (control : H2 slow fold lower upper) {bias center : ℝ}
    (biasIn : bias ∈ Icc lower upper) (zero : slow center = bias) (pos : ℝ) :
    (pos < center → slow pos < bias) ∧ (center < pos → bias < slow pos) := by
  obtain ⟨root, _, derivative, unique⟩ := control.root bias biasIn
  obtain rfl : center = root := (unique center).mp zero
  have slopePos : ∀ᶠ point in 𝓝[≠] center, 0 < slope slow center point :=
    ((contDiff_infty_iff_deriv.mp control.smooth).1 center).hasDerivAt.tendsto_slope.eventually
      (lt_mem_nhds derivative)
  constructor
  · intro before
    obtain ⟨near, earlier, positive⟩ :=
      ((show ∀ᶠ point in 𝓝[<] center, point < center from self_mem_nhdsWithin).and
        (slopePos.filter_mono (nhdsLT_le_nhdsNE center))).exists
    rw [slope_def_field, zero] at positive
    have smaller : slow near < bias := by
      rcases div_pos_iff.mp positive with both | both <;> linarith [both.1, both.2]
    by_contra! large
    obtain ⟨newRoot, strictly, eq⟩ := (isPreconnected_Iio (a := center)).intermediate_value
      earlier before control.smooth.continuous.continuousOn (show bias ∈ Icc (slow near) (slow pos)
        from ⟨smaller.le, large⟩)
    exact (show newRoot < center from strictly).ne ((unique newRoot).mp eq)
  · intro after
    obtain ⟨near, later, positive⟩ :=
      ((show ∀ᶠ point in 𝓝[>] center, center < point from self_mem_nhdsWithin).and
        (slopePos.filter_mono (nhdsGT_le_nhdsNE center))).exists
    rw [slope_def_field, zero] at positive
    have greater : bias < slow near := by
      rcases div_pos_iff.mp positive with both | both <;> linarith [both.1, both.2]
    by_contra! small
    obtain ⟨newRoot, strictly, eq⟩ := (isPreconnected_Ioi (a := center)).intermediate_value
      after later control.smooth.continuous.continuousOn (show bias ∈ Icc (slow pos) (slow near)
        from ⟨small, greater.le⟩)
    exact (show center < newRoot from strictly).ne ((unique newRoot).mp eq).symm

theorem H2.zero_in (control : H2 slow fold lower upper) : (0 : ℝ) ∈ Icc lower upper :=
  ⟨control.lowerNeg.le, control.upperPos.le⟩

theorem H2.root_strictMono (control : H2 slow fold lower upper) {first second : ℝ}
    (member : slow first ∈ Icc lower upper) (lt : slow first < slow second) : first < second := by
  rcases lt_trichotomy first second with before | same | after
  · exact before
  · exact (lt.ne (congrArg slow same)).elim
  · exact (lt.asymm ((control.sign member rfl second).1 after)).elim

end LongestPeriod
