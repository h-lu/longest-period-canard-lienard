module

public import Canard.DeepComparison

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Passage

def Sample.delta (sample : Sample) := cubeRoot sample.eps

def shallow (fast slow : ℝ → ℝ) (fold height lower upper boundary : ℝ) :=
  nearby fast slow fold height lower upper ⊓ 𝓟 {sample | ¬ Deep fold height boundary sample.eps sample.trace}

variable {fast slow : ℝ → ℝ} {fold height lower upper boundary time : ℝ} {sample : Sample} {along : Filter Sample}

theorem Family.delta (family : Family along fast slow fold height lower upper) :
    Tendsto Sample.delta along (𝓝[>] 0) := cubeRoot_limit.comp family.small

theorem Valid.delta_pos (valid : Valid fast slow lower upper sample) : 0 < sample.delta :=
  Real.rpow_pos_of_pos valid.turns.positive _

theorem Valid.delta_cube (valid : Valid fast slow lower upper sample) : sample.delta ^ 3 = sample.eps :=
  cubeRoot_cube valid.turns.positive

theorem shallow_cluster (shape : H1 fast fold height) (control : H2 slow fold lower upper) (boundary : ℝ) :
    Cluster (shallow fast slow fold height lower upper boundary) fast slow fold height lower upper
      0 fold (right fast height) height := (nearby_cluster shape control).refine inf_le_left

theorem shallow_condition : ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
    ¬ Deep fold height boundary sample.eps sample.trace :=
  eventually_inf_principal.mpr (.of_forall fun _ no => no)

theorem Valid.shallow_height (valid : Valid fast slow lower upper sample)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (no : ¬ Deep fold height boundary sample.eps sample.trace) (inside : time ∈ Icc 0 sample.peak)
    (left : abscissa sample.path time < fold) : height - sample.delta ^ 2 * boundary ≤ altitude sample.path time := by
  obtain ⟨label, pos, marked⟩ := valid.turns.marked shape control valid.member valid.delta_pos
    ((valid.turns.positions time).1.trans_lt left)
  have bound : label ≤ boundary := le_of_not_gt fun big => no ⟨label, big, marked.1⟩
  obtain ⟨point, within, eq⟩ := valid.turns.lower_left (control.center_properties valid.member valid.turns.root).1
    ((sub_lt_self height (mul_pos (pow_pos valid.delta_pos 2) pos)).trans_eq shape.top.symm) marked.1
  have before : point ≤ time := by
    by_contra! early
    exact (valid.turns.departing ⟨inside.1, early.le.trans within.2.le⟩ (Ioo_subset_Icc_self within) early).not_ge
      (left.le.trans_eq (congrArg Prod.fst eq).symm)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left bound (sq_nonneg sample.delta)) height).trans
    ((congrArg Prod.snd eq).symm.trans_le (valid.turns.rises.monotoneOn
      ⟨within.1.le, within.2.le.trans valid.turns.outward.inside.2.le⟩ inside before))

theorem shallow_minimum (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 < boundary) :
    ∀ᶠ sample in shallow fast slow fold height lower upper boundary,
      fold - 2 * Real.sqrt boundary * sample.delta ≤ sample.minimum := by
  have limits := shallow_cluster shape control boundary
  filter_upwards [limits.valid, shallow_condition, limits.first.eventually (shape.near_phi units)] with sample valid no band
  rcases le_or_gt fold sample.minimum with right | left
  · exact (sub_le_self _ (mul_nonneg (by positivity) valid.delta_pos.le)).trans right
  have level := valid.shallow_height shape control no (Ioo_subset_Icc_self valid.turns.outward.inside) left
  rw [valid.turns.west_level] at level
  change height - sample.delta ^ 2 * boundary ≤ fast sample.minimum at level
  have eq := shape.fold_expand (sample.minimum - fold)
  rw [add_sub_cancel] at eq
  have sq : (fold - sample.minimum) ^ 2 ≤ (2 * Real.sqrt boundary * sample.delta) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt pos.le]
    nlinarith [mul_le_mul_of_nonneg_left band.1.le (sq_nonneg (sample.minimum - fold))]
  linarith [le_of_sq_le_sq sq (mul_nonneg (by positivity) valid.delta_pos.le)]

end LongestPeriod.Competitor
