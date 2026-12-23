module

public import Canard.ThroughFold

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Passage
open Blowup

def foldLimit (fast : ℝ → ℝ) (fold height eta radius : ℝ) :=
  sectionLift (phi fast fold) fold '' Icc fold (middle fast fold (height - eta)) ∪
    sectionLift (fun _ => 0) fold '' Icc fold (fold + radius) ∪ (equatorArc ∪ airyArc)

variable {fast slow : ℝ → ℝ} {fold height lower upper eta radius : ℝ}

theorem fold_limit_eq (shape : H1 fast fold height) (inside : eta ∈ Icc 0 height) :
    foldLimit fast fold height eta radius = entranceLimit fast fold height eta ∪ positiveLimit fold radius := by
  have side : equatorPoint (-√2) ∈ equatorArc :=
    mem_image_of_mem _ (left_mem_Icc.mpr (neg_le_self (Real.sqrt_nonneg _)))
  have pieces : innerPoint '' Iio Airy.airyPole = innerPoint '' Iic 0 ∪ innerPoint '' Ico 0 Airy.airyPole := by
    rw [← image_union, Iic_union_Ico_eq_Iio airy_pole.positive]
  have left : innerPoint '' Iic 0 ⊆ airyArc := (image_mono (Iic_subset_Iio.mpr airy_pole.positive)).trans subset_closure
  have right : closure (innerPoint '' Ico 0 Airy.airyPole) ⊆ airyArc := closure_mono (image_mono Ico_subset_Iio_self)
  unfold foldLimit entranceLimit negativeLimit positiveLimit flatPart
  rw [middlePart_eq shape inside]
  apply Subset.antisymm
  · rintro point ((graph | flat) | equator | airy)
    · exact Or.inl (Or.inl graph)
    · exact Or.inr (Or.inl flat)
    · exact Or.inl (Or.inr (Or.inl equator))
    · rw [airy_arc_eq, pieces] at airy
      rcases airy with rfl | rfl | earlier | later
      · exact Or.inl (Or.inr (Or.inl side))
      · exact Or.inr (Or.inr horizontal_in)
      · exact Or.inl (Or.inr (Or.inr earlier))
      · exact Or.inr (Or.inr (subset_closure later))
  · rintro point ((graph | equator | earlier) | flat | later)
    · exact Or.inl (Or.inl graph)
    · exact Or.inr (Or.inl equator)
    · exact Or.inr (Or.inr (left earlier))
    · exact Or.inl (Or.inr flat)
    · exact Or.inr (Or.inr (right later))

theorem fold_limit_compact (shape : H1 fast fold height) (eta radius : ℝ) :
    IsCompact (foldLimit fast fold height eta radius) :=
  ((isCompact_Icc.image (section_continuous shape.phi_smooth.continuous fold)).union
    (isCompact_Icc.image (section_continuous continuous_const fold))).union (equator_compact.union airy_compact)

theorem fold_limit_subset (shape : H1 fast fold height) (units : Normalized fast slow fold)
    (inside : eta ∈ Icc 0 height) (short : fold + radius ≤ right fast height) :
    foldLimit fast fold height eta radius ⊆ liftedLimit fast fold height := by
  rw [limit_sections shape units]
  have endIn := (shape.middle_spec (show height - eta ∈ Icc 0 height by
    constructor <;> linarith [inside.1, inside.2])).1
  exact union_subset_union (union_subset_union
    (image_mono (Icc_subset_Icc_right (endIn.2.trans shape.right_pos.le))) (image_mono (Icc_subset_Icc_right short)))
    Subset.rfl

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases bounds stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem ThroughFold.lift_bounds
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    let sets := fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc (-caps idx) (stops idx))
    Contained along sets (foldLimit fast fold height eta radius) ∧
      ∀ point ∈ foldLimit fast fold height eta radius, Approached along sets point := by
  intro sets
  have start := passage.initial_limit shape control units
  have order : ∀ᶠ idx in along, -caps idx ≤ 0 ∧ 0 ≤ stops idx := by
    filter_upwards [passage.entrance.solutions, passage.departure.solutions] with idx crossing exit
    exact ⟨neg_nonpos.mpr (crossing.whereAt.1.trans crossing.whereAt.2), exit.pos.le⟩
  rw [fold_limit_eq shape (Ioo_subset_Icc_self passage.entrance.inside)]
  constructor
  · have before := passage.entrance.lift_upper shape control units
    have after := passage.departure.positive_upper shape control units start passage.fixed
    intro region opened covers
    filter_upwards [before.union after region opened covers, order] with idx subset ordered
    simpa only [sets, arcPoint_image, ← image_union, Icc_union_Icc_eq_Icc ordered.1 ordered.2] using subset
  · rintro point (early | late)
    · apply (passage.entrance.lift_lower shape control units point early).mono
      exact order.mono fun _ pair => image_mono (image_mono (Icc_subset_Icc_right pair.2))
    · apply (passage.departure.positive_lower shape control units start passage.fixed point late).mono
      exact order.mono fun _ pair => image_mono (image_mono (Icc_subset_Icc_left pair.1))

theorem ThroughFold.hausdorff
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    Tendsto (fun idx => hausdorffDist
      (liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc (-caps idx) (stops idx)))
      (foldLimit fast fold height eta radius)) along (𝓝 0) := by
  have both := passage.lift_bounds shape control units
  refine eventual_hausdorff ?_ (fold_limit_compact shape _ _) ⟨horizontal, Or.inr (Or.inr endpoints.2)⟩ both.1 both.2
  filter_upwards [passage.entrance.solutions, passage.departure.solutions, passage.departure.positive]
    with idx crossing exit width
  have order := (neg_nonpos.mpr (crossing.whereAt.1.trans crossing.whereAt.2)).trans exit.pos.le
  exact ⟨liftedArc_compact width isCompact_Icc (HasDerivAt.continuousOn (combined_equation crossing exit)),
    ((nonempty_Icc.mpr order).image _).image _⟩

end LongestPeriod.Passage
