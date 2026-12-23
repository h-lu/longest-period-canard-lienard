module

public import Canard.FoldStability

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Passage
open Blowup

variable {Index Source : Type*} {along : Filter Index} {sub : Filter Source} {func : Source → Index}
  {fast slow : ℝ → ℝ} {fold height lower upper eta radius : ℝ} {deltas biases caps bases bounds stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

def startAt (fold eta delta : ℝ) (path : ℝ → ℝ) := fold + delta * path (-(eta / delta ^ 2))

def exitAt (height delta stop : ℝ) := height + delta ^ 2 * stop

def piece (fold height eta delta bias stop : ℝ) (path : ℝ → ℝ) :=
  arc fold height delta bias path (Icc (-(eta / delta ^ 2)) stop)

def duration (slow : ℝ → ℝ) (fold eta delta bias stop : ℝ) (path : ℝ → ℝ) :=
  delta⁻¹ * elapsed slow fold delta bias path (-(eta / delta ^ 2)) stop

structure Scale (along : Filter Index) (deltas bases : Index → ℝ) : Prop where
  positive : ∀ᶠ idx in along, 0 < deltas idx
  recedes : Tendsto bases along atTop
  shallow : Tendsto (fun idx => deltas idx ^ 2 * bases idx) along (𝓝 0)

theorem Scale.small (data : Scale along deltas bases) : Tendsto deltas along (𝓝 0) := by
  have limit := data.shallow.sqrt
  rw [Real.sqrt_zero] at limit
  refine (limit.div_atTop (Real.tendsto_sqrt_atTop.comp data.recedes)).congr' ?_
  filter_upwards [data.positive, data.recedes.eventually_gt_atTop 0] with idx pos large
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le]
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos_of_pos large).ne'

theorem Scale.cube (data : Scale along deltas bases) : Tendsto (fun idx => deltas idx ^ 3) along (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using data.small.pow 3, ?_⟩
  exact data.positive.mono fun _ pos => pow_pos pos 3

theorem Scale.nested (data : Scale along deltas bases) (scale : ℝ) :
    ∀ᶠ idx in along, Central.window scale (deltas idx ^ 3) ⊆ Icc (-deltas idx) (deltas idx) := by
  have small : Tendsto (fun idx => scale * deltas idx ^ 2) along (𝓝 0) := by simpa using (data.small.pow 2).const_mul scale
  filter_upwards [data.positive, small.eventually (ge_mem_nhds zero_lt_one)] with idx pos bound
  have fits : scale * deltas idx ^ 3 ≤ deltas idx := by nlinarith [mul_le_mul_of_nonneg_right bound pos.le]
  exact Icc_subset_Icc (neg_le_neg fits) fits

def tube (along : Filter Index) (deltas : Index → ℝ) : Filter (Index × ℝ) :=
  comap Prod.fst along ⊓ 𝓟 {pair : Index × ℝ | pair.2 ∈ Icc (-deltas pair.1) (deltas pair.1)}

theorem tube_eventually {prop : Index × ℝ → Prop} :
    (∀ᶠ pair in tube along deltas, prop pair) ↔ ∀ᶠ idx in along, ∀ bias ∈ Icc (-deltas idx) (deltas idx), prop (idx, bias) := by
  rw [tube, eventually_inf_principal, eventually_comap]
  exact eventually_congr (Eventually.of_forall fun idx => ⟨fun all bias mem => all (idx, bias) rfl mem,
    by rintro all ⟨index, bias⟩ rfl; exact all bias⟩)

theorem tube_fst : Tendsto Prod.fst (tube along deltas) along := tendsto_comap.mono_left inf_le_left

theorem Scale.bias_small (data : Scale along deltas bases) : Tendsto Prod.snd (tube along deltas) (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (data.small.comp tube_fst)
  exact tube_eventually.mpr (Eventually.of_forall fun _ _ mem => abs_le.mpr mem)

theorem Scale.graph {scale : ℝ} (data : Scale along deltas bases)
    (inside : ∀ᶠ idx in along, |biases idx| < scale * deltas idx ^ 3) :
    Tendsto (fun idx => (idx, biases idx)) along (tube along deltas) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id, tendsto_principal.mpr ?_⟩
  filter_upwards [data.nested scale, inside] with idx subset mem
  exact subset (abs_le.mp mem.le)

theorem ThroughFold.comp
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (limit : Tendsto func sub along) :
    ThroughFold sub fast slow fold height eta radius (deltas ∘ func) (biases ∘ func) (caps ∘ func)
      (bases ∘ func) (bounds ∘ func) (stops ∘ func) (paths ∘ func) := by
  have enter := passage.entrance
  have out := passage.departure
  have escape := enter.escape
  refine ⟨⟨enter.inside, enter.narrow, limit.eventually enter.depth, ?_, limit.eventually enter.boxes,
    limit.eventually enter.solutions⟩, ⟨limit.eventually out.positive, out.small.comp limit, out.biasSmall.comp limit,
    out.large.comp limit, limit.eventually out.boxes, limit.eventually out.solutions⟩, limit.eventually passage.fixed⟩
  exact ⟨limit.eventually escape.positive, escape.biasSmall.comp limit, escape.recedes.comp limit,
    escape.shallow.comp limit, limit.eventually escape.room⟩

theorem Entrance.start_limit (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) : Tendsto (fun idx => fold + deltas idx * paths idx (-caps idx)) along
      (𝓝 (middle fast fold (height - eta))) := by
  have mem : height - eta ∈ Ioo 0 height := ⟨sub_pos.mpr entrance.inside.2, sub_lt_self _ entrance.inside.1⟩
  have approach := entrance.middle_limit (centers := caps) shape
    (entrance.escape.room.mono fun _ room => ⟨room, le_rfl⟩)
    (tendsto_const_nhds.congr' (entrance.depth.mono fun _ eq => eq.symm))
  have projected := ((shadow_continuous fold height).tendsto _).comp approach
  simp only [Function.comp_def, arcPoint, middlePoint, graph_section shape (shape.interior mem).2.1.1,
    shadow_embed] at projected
  exact (continuous_fst.tendsto _).comp projected

theorem ThroughFold.exit_limit
    (passage : ThroughFold along fast slow fold height eta radius deltas biases caps bases bounds stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold) :
    Tendsto (fun idx => exitAt height (deltas idx) (stops idx)) along (𝓝 height) := by
  simpa [exitAt] using (((passage.departure.small.pow 2).mul (passage.stop_limit shape control units)).const_add height)

abbrev Full (along : Filter Index) (fast slow : ℝ → ℝ) (fold height eta radius : ℝ)
    (deltas biases bases stops : Index → ℝ) (paths : Index → ℝ → ℝ) :=
  ThroughFold along fast slow fold height eta radius deltas biases (fun idx => eta / deltas idx ^ 2) bases
    (fun idx => radius / deltas idx) stops paths

abbrev Wide (along : Filter Index) (fast slow : ℝ → ℝ) (fold height eta radius : ℝ)
    (deltas bases : Index → ℝ) (stops : Index × ℝ → ℝ) (paths : Index × ℝ → ℝ → ℝ) :=
  Full (tube along deltas) fast slow fold height eta radius (deltas ∘ Prod.fst) Prod.snd (bases ∘ Prod.fst) stops paths

theorem wide_family (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (data : Scale along deltas bases) :
    ∃ margin > 0, ∃ size > 0, ∀ eta ∈ Ioc 0 margin, ∀ radius ∈ Ioc 0 size,
      ∃ stops paths, Wide along fast slow fold height eta radius deltas bases stops paths := by
  obtain ⟨margin, pos, size, width, works⟩ := through_fold (along := tube along deltas) shape control units
  exact ⟨margin, pos, size, width, fun eta inside radius small => works eta inside radius small _ _ _
    (tube_fst.eventually data.positive) data.bias_small (data.recedes.comp tube_fst) (data.shallow.comp tube_fst)⟩

end LongestPeriod.Passage
