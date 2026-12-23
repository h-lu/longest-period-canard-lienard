module

public import Canard.Excursion
public import Canard.Hausdorff

@[expose] public section
noncomputable section
open Filter Set Topology Metric Asymptotics
open scoped ContDiff
namespace LongestPeriod.Passage
open Blowup

variable {fast slow path : ℝ → ℝ} {fold height lower upper delta bias cap base : ℝ}

theorem EquationOn.agree {first second : ℝ → ℝ} {data : Parameters} {window : Set ℝ}
    (firstEq : EquationOn fast slow fold data first window) (secondEq : EquationOn fast slow fold data second window)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (opened : IsOpen window) (connected : IsPreconnected window)
    (regular : ∀ level ∈ window, 0 < speed slow fold data (first level))
    {level : ℝ} (member : level ∈ window) (initial : first level = second level) : EqOn first second window := by
  have smooth (point : ℝ) (inside : point ∈ window) :
      ContDiffAt ℝ 1 (fun state => rhs fast slow fold (data, state)) (graph first point) := by
    have valid : (data, graph first point) ∈ domain slow fold := regular point inside
    have joint := (rhs_smooth shape control).contDiffAt ((domain_open control).mem_nhds valid)
    exact (joint.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).comp _ (f := fun state => (data, state)) (by fun_prop)
  have same := Follows.agree opened connected firstEq.follows secondEq.follows smooth member (Prod.ext rfl initial)
  exact fun _ inside => congrArg Prod.snd (same inside)

theorem Crossing.unique (crossing : Crossing fast slow fold delta bias cap base path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : FoldBox fast slow fold delta bias cap) (inside : base ∈ Ioo 0 cap)
    {other : ℝ → ℝ} (eq : EquationOn fast slow fold (inner delta bias) other (Icc (-cap) 0))
    (initial : other (-base) = 0) : EqOn path other (Icc (-cap) 0) := by
  have first : EquationOn fast slow fold (inner delta bias) path (Ioo (-cap) 0) :=
    fun level member => crossing.equation level (Ioo_subset_Icc_self member)
  have same := first.agree (second := other) (fun level member => eq level (Ioo_subset_Icc_self member))
    shape control isOpen_Ioo isPreconnected_Ioo (fun _ member => crossing.regular box (Ioo_subset_Icc_self member))
    (show -base ∈ Ioo (-cap) 0 from ⟨neg_lt_neg inside.2, neg_neg_of_pos inside.1⟩)
    (crossing.initial.trans initial.symm)
  intro level member
  have ne : -cap ≠ 0 := (neg_neg_of_pos (inside.1.trans inside.2)).ne
  have : (𝓝[Ioo (-cap) 0] level).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo ne])
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_nhdsWithin_of_tendsto_nhds
    (crossing.equation level member).continuousAt) (tendsto_nhdsWithin_of_tendsto_nhds
      (eq level member).continuousAt) (eventually_mem_nhdsWithin.mono fun _ belongs => same belongs)

def arc (fold height delta bias : ℝ) (path : ℝ → ℝ) (window : Set ℝ) : Set Plane :=
  (fun level => position fold height (inner delta bias) level (path level)) '' window

def liftedArc (fold height delta bias : ℝ) (path : ℝ → ℝ) (window : Set ℝ) : Set Space :=
  liftSet fold height (delta ^ 3) (arc fold height delta bias path window)

theorem Crossing.least_position (crossing : Crossing fast slow fold delta bias cap base path)
    (positive : 0 < delta) (height : ℝ) :
    IsLeast (Prod.fst '' arc fold height delta bias path (Icc (-cap) 0))
      (fold + delta * leastCoord cap path) := by
  obtain ⟨level, whereAt, same⟩ := crossing.least.1
  constructor
  · exact ⟨_, mem_image_of_mem _ whereAt, by simp [position, inner, same]⟩
  · rintro _ ⟨_, ⟨point, inside, rfl⟩, rfl⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (crossing.least.2 (mem_image_of_mem path inside)) positive.le)

variable {Index : Type*} {along : Filter Index} {deltas biases caps bases : Index → ℝ}
  {paths : Index → ℝ → ℝ}

theorem scaled_lift_limit {vectors : Index → Ray} {target : Ray}
    (positive : ∀ᶠ idx in along, 0 < deltas idx) (small : Tendsto deltas along (𝓝 0))
    (converges : Tendsto vectors along (𝓝 target)) (regular : target ≠ 0) :
    Tendsto (fun idx => embed (dilate (deltas idx) (vectors idx))) along (𝓝 (0, direction target)) := by
  have bound := small.div ((gain_continuous regular).tendsto.comp converges) (gain_spec regular).1.ne'
  rw [zero_div] at bound
  refine (bound.prodMk_nhds ((direction_continuous regular).tendsto.comp converges)).congr' ?_
  filter_upwards [positive, converges.eventually_ne regular] with idx pos nz
  simp only [Pi.div_apply, Function.comp_apply, embed, gain_dilate pos nz, direction_dilate pos nz, inv_div]

theorem moving_vector (delta bias clock : ℝ) (path : ℝ → ℝ) (positive : 0 < base) :
    displacement fold height (delta ^ 3)
      (position fold height (inner delta bias) (localLevel base clock) (path (localLevel base clock))) =
      dilate (delta * √base) (localPath base path clock, -1 + tau base * clock, tau base) := by
  rw [← moving_position _ _ _ _ _ _ positive, ← moving_energy delta bias positive]
  simp [displacement, position, moving, epsilon, dilate]

theorem Escape.equatorial_arc (escape : Escape along deltas biases caps bases)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) :
    ∀ point ∈ equatorArc, Approached along
      (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc (-caps idx) 0)) point := by
  rw [← equator_covered]
  apply approached_closure
  rintro _ ⟨clock, rfl⟩
  have pos := escape.recedes.eventually_gt_atTop 0
  have positive := (escape.positive.and pos).mono fun _ both => mul_pos both.1 (Real.sqrt_pos_of_pos both.2)
  have vertical := (escape.rateSmall.mul_const clock).const_add (-1)
  rw [zero_mul, add_zero] at vertical
  have limit := scaled_lift_limit positive escape.widthSmall ((escape.moving_at shape control units solutions clock).prodMk_nhds
    (vertical.prodMk_nhds escape.rateSmall)) (chart_lower_ne _ _)
  refine approached_of_tendsto ?_ limit
  filter_upwards [pos, escape.windows clock clock] with idx large inside
  have level := inside (show clock ∈ Icc clock clock from ⟨le_rfl, le_rfl⟩)
  exact ⟨_, mem_image_of_mem _ level, congrArg embed (moving_vector _ _ _ _ large)⟩

theorem Escape.interior_left (escape : Escape along deltas biases caps bases)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (solutions : ∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx)
      (bases idx) (paths idx)) (level : ℝ) (below : level ≤ 0) :
    Approached along (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx)
      (Icc (-caps idx) 0)) (innerPoint level) := by
  have uniform := crossing_tracks shape control units escape.small escape.biasSmall escape.recedes solutions (-level)
  have limit := uniform.tendsto_at (show level ∈ Icc (- -level) 0 by simpa using below)
  have ray := scaled_lift_limit escape.positive escape.small
    (limit.prodMk_nhds (tendsto_const_nhds (x := (level, (1 : ℝ))))) (chart_inner_ne _ _)
  refine approached_of_tendsto ?_ ray
  filter_upwards [escape.recedes.eventually_ge_atTop (-level), solutions] with idx beyond solution
  have inside : level ∈ Icc (-caps idx) 0 := ⟨by linarith [solution.whereAt.2], below⟩
  exact ⟨_, mem_image_of_mem _ inside, by simp [displacement, position, inner, dilate]⟩

theorem eventually_select {Value : Type*} [Nonempty Value] {property : Index → Value → Prop}
    (available : ∀ᶠ idx in along, ∃ value, property idx value) :
    ∃ values : Index → Value, ∀ᶠ idx in along, property idx (values idx) := by
  classical
  let values := fun idx => if present : ∃ value, property idx value then present.choose else Classical.arbitrary Value
  refine ⟨values, available.mono ?_⟩
  intro idx present
  simp only [values, dite_eq_left present]
  exact present.choose_spec

theorem negative_passage (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ margin > 0, ∀ eta ∈ Ioc 0 margin, ∀ (deltas biases bases : Index → ℝ),
      (∀ᶠ idx in along, 0 < deltas idx) → Tendsto biases along (𝓝 0) → Tendsto bases along atTop →
      Tendsto (fun idx => deltas idx ^ 2 * bases idx) along (𝓝 0) →
      let caps := fun idx => eta / deltas idx ^ 2
      ∃ paths : Index → ℝ → ℝ,
        (∀ᶠ idx in along, Crossing fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx) (paths idx) ∧
          (∀ other, EquationOn fast slow fold (inner (deltas idx) (biases idx)) other (Icc (-caps idx) 0) →
            other (-bases idx) = 0 → EqOn (paths idx) other (Icc (-caps idx) 0)) ∧
          IsLeast (Prod.fst '' arc fold height (deltas idx) (biases idx) (paths idx) (Icc (-caps idx) 0))
            (fold + deltas idx * leastCoord (caps idx) (paths idx))) ∧
        (∀ cut : ℝ, TendstoUniformlyOn paths Airy.airyX along (Icc (-cut) 0)) ∧
        (∀ span > 0, TendstoUniformlyOn (fun idx => localPath (bases idx) (paths idx))
          Equator.crossing along (Ioo (-span) span)) ∧
        (∀ point ∈ equatorArc ∪ innerPoint '' Iic 0, Approached along
          (fun idx => liftedArc fold height (deltas idx) (biases idx) (paths idx) (Icc (-caps idx) 0)) point) ∧
        (fun idx => fold - (fold + deltas idx * leastCoord (caps idx) (paths idx))) ~[along]
          (fun idx => √(2 * (deltas idx ^ 2 * bases idx))) := by
  obtain ⟨margin, pos, works⟩ := fold_boxes_scaled shape control units
  refine ⟨margin, pos, ?_⟩
  intro eta small deltas biases bases positive biasSmall recedes shallow caps
  have room : ∀ᶠ idx in along, 2 * bases idx ≤ caps idx := by
    filter_upwards [positive, shallow.eventually_lt_const (half_pos small.1)] with idx width tiny
    exact (le_div_iff₀ (pow_pos width 2)).mpr (by linarith)
  have escape : Escape along deltas biases caps bases := ⟨positive, biasSmall, recedes, shallow, room⟩
  have widthSmall := escape.small.pow 2
  have biasBound := biasSmall.abs
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at widthSmall
  rw [abs_zero] at biasBound
  have boxes : ∀ᶠ idx in along, FoldBox fast slow fold (deltas idx) (biases idx) (caps idx) := by
    filter_upwards [positive, widthSmall.eventually_lt_const small.1,
      biasBound.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with idx width tiny fine
    exact works eta small _ _ width tiny.le fine.le
  have inside : ∀ᶠ idx in along, bases idx ∈ Ioo 0 (caps idx) := by
    filter_upwards [room, recedes.eventually_gt_atTop 0] with idx le gt
    exact ⟨gt, by linarith⟩
  obtain ⟨paths, solutions⟩ := eventually_select ((boxes.and inside).mono fun _ facts =>
    crossing_exists shape control facts.1 (Ioo_subset_Icc_self facts.2))
  refine ⟨paths, ?_, crossing_tracks shape control units escape.small biasSmall recedes solutions,
    fun _ gt => escape.moving_convergence shape control units solutions (neg_neg_of_pos gt) gt,
    ?_, escape.excursion shape control units boxes solutions⟩
  · filter_upwards [solutions, boxes, inside, positive] with idx sol box whereAt width
    exact ⟨sol, fun _ eq initial => sol.unique shape control box whereAt eq initial, sol.least_position width height⟩
  · rintro point (member | ⟨level, below, rfl⟩)
    · exact escape.equatorial_arc shape control units solutions _ member
    · exact escape.interior_left shape control units solutions level below

end LongestPeriod.Passage
