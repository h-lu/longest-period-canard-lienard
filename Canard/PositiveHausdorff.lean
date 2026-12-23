module

public import Canard.ExitLimit
public import Canard.ArcTopology

@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace LongestPeriod.Passage
open Blowup Airy

def flatPart (fold radius : ℝ) := sectionLift (fun _ => 0) fold '' Icc fold (fold + radius)

def positiveLimit (fold radius : ℝ) := flatPart fold radius ∪ closure (innerPoint '' Ico 0 airyPole)

theorem positive_compact (fold radius : ℝ) : IsCompact (positiveLimit fold radius) :=
  (isCompact_Icc.image (section_continuous continuous_const fold)).union
    (airy_compact.of_isClosed_subset isClosed_closure (closure_mono (image_mono Ico_subset_Iio_self)))

theorem horizontal_in : horizontal ∈ closure (innerPoint '' Ico 0 airyPole) := by
  apply mem_closure_of_tendsto outgoing
  filter_upwards [eventually_mem_nhdsWithin, (eventually_gt_nhds airy_pole.positive).filter_mono nhdsWithin_le_nhds]
    with level before after
  exact mem_image_of_mem _ ⟨after.le, before⟩

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias level radius : ℝ}

theorem arcPoint_right (positive : 0 < delta) (large : 0 < path level) :
    arcPoint fold height delta bias path level =
      chartLift (delta * path level, 1, level / path level ^ 2, 1 / path level ^ 3) := by
  have eq : (path level, level, (1 : ℝ)) = dilate (path level) (1, level / path level ^ 2, 1 / path level ^ 3) := by
    simp [dilate, mul_div_cancel₀ _ (pow_ne_zero 2 large.ne'), mul_inv_cancel₀ (pow_ne_zero 3 large.ne')]
  rw [arcPoint_inner positive, ← embed_eq_chartLift positive (chart_inner_ne _ _), eq, dilate_mul,
    embed_eq_chartLift (mul_pos positive large) (by simp)]

theorem flat_tube {region : Set Space} (opened : IsOpen region) (covers : flatPart fold radius ⊆ region) :
    ∀ᶠ params : Plane in 𝓝 (0, 0), ∀ offset ∈ Icc 0 radius, chartLift (offset, 1, params) ∈ region := by
  let sample := fun pair : Plane × ℝ => chartLift (pair.2, 1, pair.1)
  have regular (offset : ℝ) (_ : offset ∈ Icc 0 radius) : ContinuousAt sample ((0, 0), offset) := by
    exact (chartLift_continuous (data := (offset, 1, 0, 0)) (by simp)).comp
      (x := ((0, 0), offset)) (f := fun pair : Plane × ℝ => (pair.2, 1, pair.1)) (by fun_prop)
  have included (offset : ℝ) (inside : offset ∈ Icc 0 radius) : sample ((0, 0), offset) ∈ region := by
    have mem : fold + offset ∈ Icc fold (fold + radius) := ⟨le_add_of_nonneg_right inside.1,
      add_le_add_right inside.2 _⟩
    simpa [sample, chartLift, sectionLift, sectionRay] using covers (mem_image_of_mem _ mem)
  obtain ⟨params, near, _, _, within, tube⟩ := compact_tube isCompact_Icc opened regular included
  filter_upwards [near] with data belongs
  exact fun _ mem => tube _ belongs _ (within mem)

variable {Index : Type*} {along : Filter Index} {deltas biases bounds initials stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem ExitFamily.positive_upper (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (initial : Tendsto initials along (𝓝 (airyX 0))) (fixed : ∀ᶠ idx in along, deltas idx * bounds idx = radius) :
    Contained along (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc 0 (stops idx)))
      (positiveLimit fold radius) := by
  simp only [arcPoint_image]
  apply exclude_escape
  intro sub finer nontrivial levels members region opened covers misses
  have late (time : ℝ) (inside : time ∈ Ico 0 airyPole) : ∀ᶠ idx in sub, time ≤ levels idx := by
    have tracks := family.tracks shape control units airy_pole initial inside
    have innerCover : innerPoint '' Icc 0 time ⊆ region := (image_mono (Icc_subset_Ico_right inside.2)).trans
      (subset_closure.trans (subset_union_right.trans covers))
    have near := compact_interior (fold := fold) (height := height) (biases := biases) family.positive family.small
      isCompact_Icc ((Icc_subset_Ico_right inside.2).trans Ico_subset_Iio_self) tracks.2 opened innerCover
    filter_upwards [members, near.filter_mono finer, misses] with idx member good fails
    exact le_of_not_gt fun lt => fails (good _ ⟨member.1, lt.le⟩)
  have high := family.near_pole shape control units airy_pole initial finer members late
  have approach : Tendsto levels sub (𝓝 airyPole) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro bound below
      obtain ⟨time, after, before⟩ := exists_between (max_lt_iff.mpr ⟨airy_pole.positive, below⟩)
      exact (late time ⟨(max_lt_iff.mp after).1.le, before⟩).mono fun _ ge => (max_lt_iff.mp after).2.trans_le ge
    · intro bound above
      have ends := (family.stop_limit shape control units airy_pole initial).mono_left finer
      exact (members.and (ends.eventually_lt_const above)).mono fun _ both => both.1.2.trans_lt both.2
  have second := approach.div_atTop ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp high)
  have third := ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp high).const_div_atTop 1
  have tube := (second.prodMk_nhds third).eventually (flat_tube opened (subset_union_left.trans covers))
  have included : ∀ᶠ idx in sub, arcPoint fold height (deltas idx) (biases idx) (paths idx) (levels idx) ∈ region := by
    filter_upwards [family.positive.filter_mono finer, family.solutions.filter_mono finer, fixed.filter_mono finer,
      members, high.eventually_gt_atTop 0, tube] with idx width departure same member pos near
    rw [arcPoint_right width pos]
    exact near _ ⟨(mul_pos width pos).le, (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (departure.bounded member)) width.le).trans_eq same⟩
  exact (included.and misses).exists.elim fun _ both => both.2 both.1

theorem ExitFamily.interior_right (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (initial : Tendsto initials along (𝓝 (airyX 0))) (inside : level ∈ Ico 0 airyPole) :
    Approached along (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc 0 (stops idx)))
      (innerPoint level) := by
  have tracks := family.tracks shape control units airy_pole initial inside
  have limit := tracks.2.tendsto_at (right_mem_Icc.mpr inside.1)
  have ray := scaled_lift_limit family.positive family.small
    (limit.prodMk_nhds (tendsto_const_nhds (x := (level, (1 : ℝ))))) (chart_inner_ne _ _)
  refine approached_of_tendsto ?_ ray
  filter_upwards [tracks.1] with idx later
  exact ⟨_, mem_image_of_mem _ (show level ∈ Icc 0 (stops idx) from ⟨inside.1, later.le⟩),
    by simp [displacement, position, inner, dilate]⟩

theorem ExitFamily.flat_right (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (initial : Tendsto initials along (𝓝 (airyX 0))) (fixed : ∀ᶠ idx in along, deltas idx * bounds idx = radius)
    {pos : ℝ} (inside : pos ∈ Ioc fold (fold + radius)) :
    Approached along (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc 0 (stops idx)))
      (sectionLift (fun _ => 0) fold pos) := by
  have starts := family.small.mul initial
  rw [zero_mul] at starts
  have spans : ∀ᶠ idx in along, ∃ time ∈ Icc 0 (stops idx), deltas idx * paths idx time = pos - fold := by
    filter_upwards [family.solutions, starts.eventually_lt_const (sub_pos.mpr inside.1), fixed]
      with idx departure below same
    have continuous : ContinuousOn (fun time => deltas idx * paths idx time) (Icc 0 (stops idx)) :=
      continuousOn_const.mul (fun _ mem => (departure.equation _ mem).continuousAt.continuousWithinAt)
    apply intermediate_value_Icc departure.pos.le continuous
    rw [departure.first, departure.last, same]
    exact ⟨below.le, by linarith [inside.2]⟩
  obtain ⟨times, hits⟩ := eventually_select spans
  have ends := family.stop_limit shape control units airy_pole initial
  have upper := (family.small.pow 2).mul ends
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at upper
  have small : Tendsto (fun idx => deltas idx ^ 2 * times idx) along (𝓝 0) :=
    tendsto_const_nhds.squeeze' upper (hits.mono fun _ both => mul_nonneg (sq_nonneg _) both.1.1)
      (hits.mono fun _ both => mul_le_mul_of_nonneg_left both.1.2 (sq_nonneg _))
  have regular : (pos - fold, 0, 0) ≠ (0 : Ray) := by simp [(sub_pos.mpr inside.1).ne']
  have eps := family.small.pow 3
  rw [zero_pow (by decide : (3 : ℕ) ≠ 0)] at eps
  have ray := (embed_continuous regular).tendsto.comp
    ((tendsto_const_nhds (x := pos - fold)).prodMk_nhds (small.prodMk_nhds eps))
  rw [section_agrees inside.1, mul_zero]
  refine approached_of_tendsto ?_ ray
  filter_upwards [hits] with idx hit
  exact ⟨_, mem_image_of_mem _ hit.1, by simp [displacement, position, inner, hit.2]⟩

theorem ExitFamily.positive_lower (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (initial : Tendsto initials along (𝓝 (airyX 0))) (fixed : ∀ᶠ idx in along, deltas idx * bounds idx = radius) :
    ∀ point ∈ positiveLimit fold radius, Approached along (fun idx => liftedArc fold height (deltas idx)
      (biases idx) (paths idx) (Icc 0 (stops idx))) point := by
  have lower := approached_closure (limit := innerPoint '' Ico 0 airyPole)
    (fun _ ⟨_, inside, same⟩ => same ▸ family.interior_right shape control units initial inside)
  rintro point (⟨pos, range, rfl⟩ | inside)
  · rcases range.1.eq_or_lt with rfl | beyond
    · rw [flat_end]; exact lower _ horizontal_in
    · exact family.flat_right shape control units initial fixed ⟨beyond, range.2⟩
  · exact lower _ inside

theorem ExitFamily.positive_hausdorff (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (initial : Tendsto initials along (𝓝 (airyX 0))) (fixed : ∀ᶠ idx in along, deltas idx * bounds idx = radius) :
    Tendsto (fun idx => hausdorffDist (liftedArc fold height (deltas idx) (biases idx) (paths idx)
      (Icc 0 (stops idx))) (positiveLimit fold radius)) along (𝓝 0) := by
  refine eventual_hausdorff ?_ (positive_compact _ _) ⟨horizontal, Or.inr horizontal_in⟩
    (family.positive_upper shape control units initial fixed) (family.positive_lower shape control units initial fixed)
  filter_upwards [family.positive, family.solutions] with idx width departure
  exact ⟨liftedArc_compact width isCompact_Icc
    (fun level mem => (departure.equation level mem).continuousAt.continuousWithinAt),
    ((nonempty_Icc.mpr departure.pos.le).image _).image _⟩

end LongestPeriod.Passage
