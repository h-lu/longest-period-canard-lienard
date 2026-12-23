module

public import Canard.CrossingSegment

@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {Target : Type*} [MetricSpace Target]
  {family : Index → Set Target} {limit : Set Target}

theorem eventual_hausdorff (regular : ∀ᶠ idx in along, IsCompact (family idx) ∧ (family idx).Nonempty)
    (compact : IsCompact limit) (inhabited : limit.Nonempty)
    (upper : Contained along family limit) (lower : ∀ point ∈ limit, Approached along family point) :
    Tendsto (fun idx => hausdorffDist (family idx) limit) along (𝓝 0) := by
  classical
  let fixed := fun idx => if IsCompact (family idx) ∧ (family idx).Nonempty then family idx else limit
  have same : fixed =ᶠ[along] family := regular.mono fun _ ok => ite_eq_left ok
  have good (idx : Index) : IsCompact (fixed idx) ∧ (fixed idx).Nonempty := by
    unfold fixed
    split
    · assumption
    · exact ⟨compact, inhabited⟩
  have convergence : Tendsto (fun idx => hausdorffDist (fixed idx) limit) along (𝓝 0) := by
    apply (hausdorff_iff (fun idx => (good idx).1) (fun idx => (good idx).2) compact inhabited).mpr
    constructor
    · intro region opened contains
      filter_upwards [same, upper region opened contains] with idx eq included
      rwa [eq]
    · intro point inside region opened near
      filter_upwards [same, lower point inside region opened near] with idx eq reached
      rwa [eq]
  exact convergence.congr' (same.mono fun _ eq => congrArg (fun part => hausdorffDist part limit) eq)

theorem exclude_escape {domain : Index → Set ℝ} {sample : Index → ℝ → Target}
    (excluded : ∀ (sub : Filter Index), sub ≤ along → sub.NeBot → ∀ values : Index → ℝ,
      (∀ᶠ idx in sub, values idx ∈ domain idx) → ∀ (region : Set Target), IsOpen region → limit ⊆ region →
      ¬ (∀ᶠ idx in sub, sample idx (values idx) ∉ region)) :
    Contained along (fun idx => sample idx '' domain idx) limit := by
  intro region opened covers
  by_contra absent
  have often : ∃ᶠ idx in along, ∃ value ∈ domain idx, sample idx value ∉ region := by
    by_contra none
    apply absent
    filter_upwards [not_frequently.mp none] with idx no
    rintro _ ⟨value, member, rfl⟩
    exact by_contra fun fail => no ⟨value, member, fail⟩
  let sub := along ⊓ 𝓟 {idx | ∃ value ∈ domain idx, sample idx value ∉ region}
  have available : ∀ᶠ idx in sub, ∃ value, value ∈ domain idx ∧ sample idx value ∉ region :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ proof => proof)
  obtain ⟨values, chosen⟩ := Passage.eventually_select available
  exact excluded sub inf_le_left (frequently_iff_neBot.mp often) values
    (chosen.mono fun _ both => both.1) region opened covers (chosen.mono fun _ both => both.2)

theorem compact_tube {Param : Type*} [TopologicalSpace Param] {center : Param}
    {window : Set ℝ} {sample : Param × ℝ → Target} {region : Set Target}
    (compact : IsCompact window) (opened : IsOpen region)
    (regular : ∀ level ∈ window, ContinuousAt sample (center, level))
    (covered : ∀ level ∈ window, sample (center, level) ∈ region) :
    ∃ params ∈ 𝓝 center, ∃ times : Set ℝ, IsOpen times ∧ window ⊆ times ∧
      ∀ data ∈ params, ∀ level ∈ times, sample (data, level) ∈ region := by
  have inner : {center} ×ˢ window ⊆ interior (sample ⁻¹' region) := by
    rintro ⟨data, level⟩ ⟨rfl : data = center, member⟩
    exact mem_interior_iff_mem_nhds.mpr ((regular level member).preimage_mem_nhds
      (opened.mem_nhds (covered level member)))
  obtain ⟨params, times, near, openTimes, has, covers, included⟩ := generalized_tube_lemma
    isCompact_singleton compact isOpen_interior inner
  exact ⟨params, near.mem_nhds (has (mem_singleton _)), times, openTimes, covers,
    fun data inside level good => interior_subset (s := sample ⁻¹' region)
      (included (a := (data, level)) ⟨inside, good⟩)⟩

namespace Passage
open Blowup

variable {fold height delta bias : ℝ} {path : ℝ → ℝ} {window : Set ℝ}

def chartLift (data : ℝ × Ray) : Space := (data.1 / gain data.2, direction data.2)

theorem chartLift_continuous {data : ℝ × Ray} (regular : data.2 ≠ 0) : ContinuousAt chartLift data :=
  (continuousAt_fst.div ((gain_continuous regular).comp continuousAt_snd) (gain_spec regular).1.ne').prodMk
    ((direction_continuous regular).comp continuousAt_snd)

theorem embed_eq_chartLift {vec : Ray} (positive : 0 < delta) (regular : vec ≠ 0) :
    embed (dilate delta vec) = chartLift (delta, vec) := by
  simp [embed, gain_dilate positive regular, direction_dilate positive regular, chartLift]

def arcPoint (fold height delta bias : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  embed (displacement fold height (delta ^ 3) (position fold height (inner delta bias) level (path level)))

theorem arcPoint_image (fold height delta bias : ℝ) (path : ℝ → ℝ) (window : Set ℝ) :
    liftedArc fold height delta bias path window = arcPoint fold height delta bias path '' window := by
  rw [liftedArc, liftSet, arc, image_image]
  rfl

theorem arcPoint_inner (positive : 0 < delta) (level : ℝ) :
    arcPoint fold height delta bias path level = chartLift (delta, path level, level, 1) := by
  rw [← embed_eq_chartLift positive (chart_inner_ne _ _)]
  simp [arcPoint, displacement, position, inner, dilate]

theorem arcPoint_lower (positive : 0 < delta) {depth : ℝ} (deep : 0 < depth) :
    arcPoint fold height delta bias path (-depth) = chartLift (delta * √depth, path (-depth) / √depth, -1, tau depth) := by
  rw [← embed_eq_chartLift (mul_pos positive (Real.sqrt_pos_of_pos deep)) (chart_lower_ne _ _)]
  apply congrArg embed
  simpa [localLevel, localPath] using moving_vector (fold := fold) (height := height) delta bias 0 path deep

theorem liftedArc_compact (positive : 0 < delta) (compact : IsCompact window) (regular : ContinuousOn path window) :
    IsCompact (liftedArc fold height delta bias path window) := by
  apply lift_compact (pow_pos positive 3)
  apply compact.image_of_continuousOn
  unfold position
  fun_prop

variable {deltas biases : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem compact_interior (positive : ∀ᶠ idx in along, 0 < deltas idx) (small : Tendsto deltas along (𝓝 0))
    (compact : IsCompact window) (inside : window ⊆ Iio Airy.airyPole)
    (uniform : TendstoUniformlyOn paths Airy.airyX along window)
    {region : Set Space} (opened : IsOpen region) (covered : innerPoint '' window ⊆ region) :
    ∀ᶠ idx in along, ∀ level ∈ window, arcPoint fold height (deltas idx) (biases idx) (paths idx) level ∈ region := by
  let sample := fun input : Plane × ℝ => chartLift (input.1.1, Airy.airyX input.2 + input.1.2, input.2, 1)
  have regular (level : ℝ) (mem : level ∈ window) : ContinuousAt sample ((0, 0), level) := by
    have cont := (Airy.attracting_branch.2.1 level (inside mem)).continuousAt
    exact (chartLift_continuous (chart_inner_ne _ _)).comp (f := fun input : Plane × ℝ =>
      (input.1.1, Airy.airyX input.2 + input.1.2, input.2, 1))
      (continuousAt_fst.fst.prodMk (((cont.comp continuousAt_snd).add continuousAt_fst.snd).prodMk
        (continuousAt_snd.prodMk continuousAt_const)))
  have covers (level : ℝ) (mem : level ∈ window) : sample ((0, 0), level) ∈ region := by
    simpa [sample, chartLift, innerPoint, innerChart] using covered (mem_image_of_mem _ mem)
  obtain ⟨params, near, _, _, included, tube⟩ := compact_tube compact opened regular covers
  obtain ⟨radius, pos, fits⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [positive, small (ball_mem_nhds 0 pos), Metric.tendstoUniformlyOn_iff.mp uniform radius pos]
    with idx width tiny close
  intro level member
  have good : (deltas idx, paths idx level - Airy.airyX level) ∈ params := by
    apply fits
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨tiny, ?_⟩
    simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using close level member
  rw [arcPoint_inner width]
  simpa [sample] using tube _ good level (included member)

end Passage
end LongestPeriod
