module

public import Canard.Marker
public import Canard.BranchCoverage

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod
open Blowup

theorem graph_away {func : ℝ → ℝ} {fold height start stop : ℝ} (inside : fold < start) :
    (fold, height) ∉ graphPiece func start stop := by
  rintro ⟨pos, mem, eq⟩
  exact inside.not_ge (mem.1.trans_eq (show pos = fold from congrArg Prod.fst eq))

theorem Blowup.lift_graph {fast : ℝ → ℝ} {fold height start stop : ℝ} (shape : H1 fast fold height)
    (inside : fold < start) : liftSet fold height 0 (graphPiece fast start stop) =
      sectionLift (phi fast fold) fold '' Icc start stop := by
  rw [liftSet, graphPiece, image_image]
  exact EqOn.image_eq fun _ mem => (graph_section shape (inside.trans_le mem.1)).symm

theorem Blowup.lift_flat {fold height start stop : ℝ} (inside : fold < start) :
    liftSet fold height 0 (graphPiece (fun _ => height) start stop) =
      sectionLift (fun _ => 0) fold '' Icc start stop := by
  rw [liftSet, graphPiece, image_image]
  exact EqOn.image_eq fun _ mem => (flat_section height (inside.trans_le mem.1)).symm

theorem Blowup.lift_union (fold height eps : ℝ) (first last : Set Plane) :
    liftSet fold height eps (first ∪ last) = liftSet fold height eps first ∪ liftSet fold height eps last := image_union ..

namespace Passage
variable {Index : Type*} {along : Filter Index} {fast slow : ℝ → ℝ} {fold height lower upper : ℝ}
  {deltas bases : Index → ℝ} {route : Route fast slow fold height} {laps : Index → Lap}

theorem Route.covers (route : Route fast slow fold height) (shape : H1 fast fold height)
    (units : Normalized fast slow fold) :
    liftSet fold height 0 (graphPiece fast (-route.cut) route.cut) ∪
      (liftSet fold height 0 (graphPiece fast (middle fast fold (height - route.eta)) (-route.cut)) ∪
        (foldLimit fast fold height route.eta route.radius ∪
          liftSet fold height 0 (graphPiece (fun _ => height) (fold + route.radius) route.port)) ∪
        liftSet fold height 0 (Branch.limitArc fast route.cut (right fast height) height route.port)) =
      liftedLimit fast fold height := by
  let mid := middle fast fold (height - route.eta)
  let graph := sectionLift (phi fast fold) fold
  let flat := sectionLift (fun _ => 0) fold
  have order := (shape.interior route.sections.high).2.1.1
  have next : mid ≤ -route.cut := by unfold mid; linarith [route.sections.middlePart.inner.1]
  have pair := neg_le_self route.sections.positive.le
  have cut := shape.negative.trans route.sections.positive
  have port := cut.trans route.sections.beyond.1
  have small := route.sections.beyond.1.trans route.sections.beyond.2
  have graphEq : graph '' Icc fold mid ∪ graph '' Icc mid (-route.cut) ∪ graph '' Icc (-route.cut) route.cut ∪
      graph '' Icc route.cut (right fast height) = graph '' Icc fold (right fast height) := by
    rw [← image_union, Icc_union_Icc_eq_Icc order.le next, ← image_union,
      Icc_union_Icc_eq_Icc (route.sections.short shape).le pair, ← image_union, Icc_union_Icc_eq_Icc cut.le small.le]
  have flatEq : flat '' Icc fold (fold + route.radius) ∪ flat '' Icc (fold + route.radius) route.port ∪
      flat '' Icc route.port (right fast height) = flat '' Icc fold (right fast height) := by
    rw [← image_union, Icc_union_Icc_eq_Icc route.departure.1.le route.channel.order.le,
      ← image_union, Icc_union_Icc_eq_Icc port.le route.sections.beyond.2.le]
  rw [limit_sections shape units, lift_graph shape (route.sections.short shape), lift_graph shape order,
    lift_flat route.departure.1, Branch.limitArc, lift_union, lift_graph shape cut, lift_flat port, foldLimit,
    ← graphEq, ← flatEq]
  unfold graph flat mid
  ac_rfl

theorem Assembled.left_runs (built : Assembled along deltas bases route laps) (shape : H1 fast fold height) :
    Branch.Runs along route.sections.middlePart (-middle fast fold (height - route.eta)) (fun idx => deltas idx ^ 3)
      (fun idx => -(laps idx).bias) (fun _ => height - route.eta)
      (fun idx => -startAt fold route.eta (deltas idx) (laps idx).foldPath)
      (fun idx => (laps idx).first) (fun idx => (laps idx).before) := by
  exact ⟨⟨route.sections.middlePart.inner.1, le_rfl⟩, built.scale.cube,
    by simpa using built.passage.departure.biasSmall.neg, tendsto_const_nhds,
    (built.passage.entrance.start_limit shape).neg, built.runs.mono fun _ run => run.circuit.legs.first⟩

theorem Assembled.right_runs (built : Assembled along deltas bases route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    Branch.Runs along route.sections.rightPart route.port (fun idx => deltas idx ^ 3) (fun idx => (laps idx).bias)
      (fun idx => (laps idx).jump route.port) (fun _ => route.port) (fun idx => (laps idx).last)
      (fun idx => (laps idx).after) := by
  refine ⟨Ioo_subset_Ioc_self route.sections.beyond, built.scale.cube, built.passage.departure.biasSmall,
    ?_, tendsto_const_nhds, built.runs.mono fun _ run => run.circuit.legs.last⟩
  have small := (built.scale.cube.mono_right nhdsWithin_le_nhds).mul_const route.channel.cost
  have start := built.passage.exit_limit shape control units
  rw [zero_mul] at small
  have close : Tendsto (fun idx => (laps idx).jump route.port - exitAt height (deltas idx) (laps idx).stop) along (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ small
    filter_upwards [built.runs, built.scale.positive] with idx run pos
    exact run.jump.estimate (pow_pos pos _) run.bounded _ (right_mem_Icc.mpr route.channel.order.le)
  simpa only [sub_add_cancel, zero_add] using close.add start

theorem Assembled.lifted (built : Assembled along deltas bases route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    SetLimit along (fun idx => liftSet fold height (deltas idx ^ 3) (route.orbit (deltas idx) (laps idx)))
      (liftedLimit fast fold height) := by
  have small := built.scale.cube.mono_right nhdsWithin_le_nhds
  have center := Central.segment_limit (paths := fun idx => (laps idx).center) (biases := fun idx => (laps idx).bias)
    shape route.corridor.toBand (route.sections.short shape) built.scale.cube
    (built.runs.mono fun _ run => run.circuit.closed.segment)
  have left := (built.left_runs shape).reflected
  rw [neg_neg] at left
  have leftLift := left.lift (graphPiece_compact shape.smooth.continuous _ _) small
    (height := height) (graph_away (shape.interior route.sections.high).2.1.1)
  have right := (built.right_runs shape control units).limit
  have cut := shape.negative.trans route.sections.positive
  have rightLift := right.lift ((graphPiece_compact shape.smooth.continuous _ _).union
    (graphPiece_compact continuous_const _ _)) small (fold := fold) (height := height)
    (fun mem => mem.elim (graph_away cut) (graph_away (cut.trans route.sections.beyond.1)))
  have jump := route.channel.limit (paths := fun idx => (laps idx).jump) (biases := fun idx => (laps idx).bias)
    route.departure.1 built.scale.cube (built.passage.exit_limit shape control units)
    (built.runs.mono fun _ run => ⟨run.bounded, run.jump⟩)
  have foldBounds := built.passage.lift_bounds shape control units
  have top := SetLimit.mk foldBounds.1 foldBounds.2
  rw [← route.covers shape units]
  simp only [Route.orbit, Branch.outerArc, Route.arc, upperArc, lift_union]
  exact center.union ((leftLift.union (top.union jump)).union rightLift)

theorem Assembled.hausdorff (built : Assembled along deltas bases route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    Tendsto (fun idx => hausdorffDist (liftSet fold height (deltas idx ^ 3) (route.orbit (deltas idx) (laps idx)))
      (liftedLimit fast fold height)) along (𝓝 0) ∧
    Tendsto (fun idx => hausdorffDist (route.orbit (deltas idx) (laps idx)) (gamma fast fold height)) along (𝓝 0) := by
  have limit := built.lifted shape control units
  have compact := limit_compact shape units
  have projected := limit.image compact (tendsto_const_nhds (x := (0 : ℝ))) (func := fun _ => shadow fold height)
    (fun _ _ => (shadow_continuous fold height).continuousAt.comp continuousAt_snd)
  simp only [shadow_lift, shadow_limit shape] at projected
  refine ⟨limit.hausdorff ?_ compact (limit_nonempty ..),
    projected.hausdorff ?_ shape.gamma_compact shape.gamma_nonempty⟩
  · filter_upwards [built.runs, built.scale.positive] with idx run pos
    exact ⟨lift_compact (pow_pos pos _) run.cycle.compact, run.cycle.nonempty.image _⟩
  · exact built.runs.mono fun _ run => ⟨run.cycle.compact, run.cycle.nonempty⟩

end Passage
end LongestPeriod
