module

public import Canard.LabelChart

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace LongestPeriod.Passage

def depthAt (data : Plane) := data.1 ^ 2 * data.2

def escaping : Filter Plane :=
  comap Prod.fst (𝓝[>] 0) ⊓ (comap Prod.snd atTop ⊓ comap depthAt (𝓝[>] 0))

def wedge (width threshold depth : ℝ) : Set Plane :=
  Prod.fst ⁻¹' Ioo 0 width ∩ (Prod.snd ⁻¹' Ioi threshold ∩ depthAt ⁻¹' Ioo 0 depth)

theorem escaping_basis : escaping.HasBasis
    (fun bounds : ℝ × Plane => 0 < bounds.1 ∧ 0 < bounds.2.1 ∧ 0 < bounds.2.2)
    (fun bounds => wedge bounds.1 bounds.2.1 bounds.2.2) :=
  ((nhdsGT_basis 0).comap Prod.fst).inf (((atTop_basis_Ioi' 0).comap Prod.snd).inf
    ((nhdsGT_basis 0).comap depthAt))

theorem open_wedge (width threshold depth : ℝ) : IsOpen (wedge width threshold depth) := by
  have cont : Continuous depthAt := by unfold depthAt; fun_prop
  exact (isOpen_Ioo.preimage continuous_fst).inter ((isOpen_Ioi.preimage continuous_snd).inter
    (isOpen_Ioo.preimage cont))

theorem escape_near {prop : Plane → Prop} (event : ∀ᶠ data in escaping, prop data) :
    ∀ᶠ data in escaping, ∀ᶠ label in 𝓝 data.2, prop (data.1, label) := by
  obtain ⟨bounds, positive, works⟩ := escaping_basis.eventually_iff.mp event
  refine escaping_basis.eventually_iff.mpr ⟨bounds, positive, ?_⟩
  intro data mem
  have near : Tendsto (fun label => (data.1, label)) (𝓝 data.2) (𝓝 data) := tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (near.eventually ((open_wedge _ _ _).eventually_mem mem)).mono fun _ inside => works inside

theorem universal_scale : Scale escaping Prod.fst Prod.snd := by
  have first : Tendsto (Prod.fst : Plane → ℝ) escaping (𝓝[>] 0) := tendsto_comap.mono_left inf_le_left
  have last : Tendsto depthAt escaping (𝓝[>] 0) := tendsto_comap.mono_left (inf_le_right.trans inf_le_right)
  exact ⟨first.eventually eventually_mem_nhdsWithin, tendsto_comap.mono_left (inf_le_right.trans inf_le_left),
    last.mono_right nhdsWithin_le_nhds⟩

variable {Index : Type*} {along : Filter Index} {deltas bases : Index → ℝ}
  {fast slow : ℝ → ℝ} {fold height lower upper : ℝ} {route : Route fast slow fold height} {laps : Plane → Lap}

theorem Scale.toward (scale : Scale along deltas bases) : Tendsto (fun idx => (deltas idx, bases idx)) along escaping := by
  have near : Tendsto deltas along (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨scale.small, scale.positive⟩
  have last : ∀ᶠ idx in along, deltas idx ^ 2 * bases idx ∈ Ioi 0 := by
    filter_upwards [scale.positive, scale.recedes.eventually_gt_atTop 0] with idx pos big
    exact mul_pos (pow_pos pos 2) big
  exact tendsto_inf.mpr ⟨tendsto_comap_iff.mpr near, tendsto_inf.mpr ⟨tendsto_comap_iff.mpr scale.recedes,
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨scale.shallow, last⟩)⟩⟩

abbrev Atlas (route : Route fast slow fold height) (laps : Plane → Lap) :=
  Assembled escaping Prod.fst Prod.snd route laps

theorem Assembled.reindex (built : Atlas route laps) (scale : Scale along deltas bases) :
    Assembled along deltas bases route (fun idx => laps (deltas idx, bases idx)) :=
  ⟨built.passage.comp scale.toward, scale.toward.eventually built.runs⟩

def biasAt (laps : Plane → Lap) (delta label : ℝ) := (laps (delta, label)).bias

def Route.periodAt (route : Route fast slow fold height) (laps : Plane → Lap) (delta label : ℝ) :=
  route.period delta (laps (delta, label))

def Route.traceAt (route : Route fast slow fold height) (laps : Plane → Lap) (delta label : ℝ) :=
  route.orbit delta (laps (delta, label))

theorem Assembled.linear_change (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ᶠ data in escaping, LinearChange (biasAt laps data.1) data.2 := by
  obtain ⟨box⟩ := height_control shape control route.departure
  obtain ⟨rate, pos, limit⟩ := route.attenuated
  have valid := built.controlled shape control units box pos limit
  filter_upwards [valid, escape_near valid] with data here near
  refine IsBigO.of_bound (max (2 * height) box.span / data.1 ^ 3 * data.1 ^ 2) ?_
  filter_upwards [near] with label nearby
  have estimate := nearby.shift_bound here.toAnchor shape control pos here.tiny
  have same : height - data.1 ^ 2 * label - (height - data.1 ^ 2 * data.2) = -(data.1 ^ 2 * (label - data.2)) := by ring
  rw [same, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg data.1), ← mul_assoc] at estimate
  exact estimate

theorem Assembled.chart (built : Atlas route laps) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    ∀ᶠ data in escaping, LabelChart fast slow fold height data.1 (data.1 ^ 3) data.2 (biasAt laps data.1)
      (route.periodAt laps data.1) (route.traceAt laps data.1) := by
  filter_upwards [built.linear_change shape control units, escape_near (built.actual shape control units),
    built.stability shape control units, universal_scale.positive, universal_scale.recedes.eventually_gt_atTop 0]
    with data variation existsNear stability pos after
  exact label_chart shape control pos after variation (existsNear.mono fun _ actual =>
    ⟨actual.2.1, actual.2.2.1⟩) stability.1

end LongestPeriod.Passage
