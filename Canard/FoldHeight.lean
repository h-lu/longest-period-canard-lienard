module

public import Canard.FoldFamily

@[expose] public section
noncomputable section
open Filter Set Topology Metric MeasureTheory
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {family : Index → ℝ → ℝ} {limit : ℝ → ℝ}

theorem uniform_of_selection {domain : Set ℝ} (compact : IsCompact domain) (continuous : ContinuousOn limit domain)
    (works : ∀ sub : Filter Index, sub ≤ along → sub.NeBot → ∀ values : Index → ℝ,
      (∀ᶠ idx in sub, values idx ∈ domain) → ∀ pos ∈ domain, Tendsto values sub (𝓝 pos) →
      Tendsto (fun idx => family idx (values idx)) sub (𝓝 (limit pos))) :
    TendstoUniformlyOn family limit along domain := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro tolerance positive
  by_contra absent
  have frequent : ∃ᶠ idx in along, ∃ pos ∈ domain, tolerance ≤ dist (limit pos) (family idx pos) := by
    exact (not_eventually.mp absent).mono fun _ fail => by push Not at fail; exact fail
  let sub := along ⊓ 𝓟 {idx | ∃ pos ∈ domain, tolerance ≤ dist (limit pos) (family idx pos)}
  have live : sub.NeBot := frequently_iff_neBot.mp frequent
  have available : ∀ᶠ idx in sub, ∃ pos ∈ domain, tolerance ≤ dist (limit pos) (family idx pos) :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ proof => proof)
  obtain ⟨values, chosen⟩ := Passage.eventually_select available
  obtain ⟨pos, mem, fine, finer, nontrivial, tends⟩ := compact_selection compact (chosen.mono fun _ pair => pair.1)
  have good := chosen.filter_mono finer
  have inside := good.mono fun _ pair => pair.1
  have result := works fine (finer.trans inf_le_left) nontrivial values inside pos mem tends
  have toward := (continuous pos mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tends, inside⟩)
  have zero := toward.dist result
  rw [dist_self] at zero
  exact positive.not_ge (ge_of_tendsto zero (good.mono fun _ pair => pair.2))

theorem uniform_integral {start stop : ℝ} (order : start < stop)
    (continuous : ContinuousOn limit (Icc start stop))
    (regular : ∀ᶠ idx in along, ContinuousOn (family idx) (Icc start stop))
    (uniform : TendstoUniformlyOn family limit along (Icc start stop)) :
    Tendsto (fun idx => ∫ time in start..stop, family idx time) along (𝓝 (∫ time in start..stop, limit time)) := by
  apply Metric.tendsto_nhds.mpr
  intro tolerance positive
  have long := sub_pos.mpr order
  have small := div_pos (half_pos positive) long
  filter_upwards [regular, Metric.tendstoUniformlyOn_iff.mp uniform _ small] with idx cont close
  rw [dist_comm, dist_eq_norm_sub, ← intervalIntegral.integral_sub (continuous.intervalIntegrable_of_Icc order.le)
    (cont.intervalIntegrable_of_Icc order.le)]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := start) (b := stop)
    (f := fun time => limit time - family idx time) (C := tolerance / 2 / (stop - start)) (fun time mem => by
      rw [← dist_eq_norm_sub]
      exact (close _ (by simpa only [uIcc_of_le order.le] using uIoc_subset_uIcc mem)).le)
  rw [abs_of_pos long, div_mul_cancel₀ _ long.ne'] at bound
  exact bound.trans_lt (half_lt_self positive)

namespace Passage
open Blowup

def atHeight (fold height delta : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  fold + delta * path (-((height - level) / delta ^ 2))

def weighted (slow weight : ℝ → ℝ) (bias pos : ℝ) := weight pos * density slow bias pos

def pull (slow weight : ℝ → ℝ) (fold height delta bias : ℝ) (path : ℝ → ℝ) (level : ℝ) :=
  weighted slow weight bias (atHeight fold height delta path level)

def reference (fast slow weight : ℝ → ℝ) (fold level : ℝ) := weighted slow weight 0 (middle fast fold level)

variable {fast slow weight : ℝ → ℝ} {fold height lower upper eta level : ℝ}
  {deltas biases bases caps levels : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem Entrance.depths (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths) :
    ∀ᶠ idx in along, ∀ point ∈ Icc (height - eta) height, (height - point) / deltas idx ^ 2 ∈ Icc 0 (caps idx) := by
  filter_upwards [entrance.depth, entrance.escape.positive] with idx depth pos
  intro point mem
  exact ⟨div_nonneg (sub_nonneg.mpr mem.2) (sq_nonneg _),
    (div_le_iff₀ (pow_pos pos 2)).mpr (by linarith [mem.1])⟩

theorem Entrance.coord_limit (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (inside : ∀ᶠ idx in along, levels idx ∈ Icc (height - eta) height)
    (here : level ∈ Icc (height - eta) height) (toward : Tendsto levels along (𝓝 level)) :
    Tendsto (fun idx => atHeight fold height (deltas idx) (paths idx) (levels idx)) along
      (𝓝 (middle fast fold level)) := by
  let depths := fun idx => (height - levels idx) / deltas idx ^ 2
  have fits : ∀ᶠ idx in along, depths idx ∈ Icc 0 (caps idx) :=
    (entrance.depths.and inside).mono fun _ both => both.1 _ both.2
  have drops : Tendsto (fun idx => deltas idx ^ 2 * depths idx) along (𝓝 (height - level)) := by
    apply (toward.const_sub height).congr'
    filter_upwards [entrance.escape.positive] with idx pos
    exact (mul_div_cancel₀ _ (pow_pos pos 2).ne').symm
  rcases here.2.eq_or_lt with same | below
  · subst level
    rw [sub_self] at drops
    have bound := ((entrance.escape.small.pow 2).add drops).sqrt.const_mul 3
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_zero, mul_zero] at bound
    have close : Tendsto (fun idx => deltas idx * paths idx (-depths idx)) along (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ bound
      filter_upwards [entrance.escape.positive, entrance.solutions, fits] with idx pos sol mem
      simp only [Function.comp_apply, abs_mul, abs_of_pos pos]
      apply le_trans (mul_le_mul_of_nonneg_left (sol.above _ mem) pos.le)
      rw [← mul_one_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le, wall, mul_left_comm]
    have endEq : middle fast fold height = fold := by
      rw [← shape.top, shape.mid_inverse (left_mem_Icc.mpr shape.negative.le)]
    rw [endEq]
    simpa only [add_zero, atHeight, depths] using close.const_add fold
  · have small := entrance.escape.shallow.const_mul 2
    rw [mul_zero] at small
    have good : ∀ᶠ idx in along, depths idx ∈ Icc (2 * bases idx) (caps idx) := by
      filter_upwards [entrance.escape.positive, fits, small.eventually_lt drops (sub_pos.mpr below)] with idx pos mem tiny
      refine ⟨(mul_le_mul_iff_right₀ (pow_pos pos 2)).mp ?_, mem.2⟩
      linarith
    have result := entrance.middle_limit shape good drops
    have projected := ((shadow_continuous fold height).tendsto _).comp result
    have interior : level ∈ Ioo 0 height := ⟨(sub_pos.mpr entrance.inside.2).trans_le here.1, below⟩
    simp only [Function.comp_def, arcPoint, middlePoint, sub_sub_cancel, graph_section shape (shape.interior interior).2.1.1,
      shadow_embed] at projected
    exact (continuous_fst.tendsto _).comp projected

end Passage
end LongestPeriod
