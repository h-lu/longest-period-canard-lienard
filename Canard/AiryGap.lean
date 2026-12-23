module

public import Canard.ShallowMinimum

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor
open Airy Passage

variable {fast slow : ℝ → ℝ} {fold height lower upper depth : ℝ}

theorem strict_airy_lower (pos : 0 < depth) :
    ∃ curve rate : ℝ → ℝ, curve (-depth) < 0 ∧ airyX 0 < curve 0 ∧
      (∀ time ∈ Icc (-depth) 0, HasDerivAt curve (rate time) time) ∧
      (∀ time ∈ Icc (-depth) 0, ContinuousAt rate time) ∧
      ∀ time ∈ Icc (-depth) 0, rate time < time + curve time ^ 2 / 2 := by
  have reg (time : ℝ) (mem : time ∈ Icc (-depth) 0) := attracting_branch.2.1 time (mem.2.trans_lt attracting_branch.1)
  have cont : ContinuousOn airyX (Icc (-depth) 0) := HasDerivAt.continuousOn reg
  obtain ⟨point, _, least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (neg_nonpos.mpr pos.le)) cont
  let gain := airyX point - 1
  let shift := fun time => (-airyX (-depth) / 2) * Real.exp (gain * (time + depth))
  have positive (time : ℝ) : 0 < shift time :=
    mul_pos (half_pos (neg_pos.mpr (negative_on_left (neg_nonpos.mpr pos.le)))) (Real.exp_pos _)
  have change (time : ℝ) : HasDerivAt shift (gain * shift time) time := by
    apply ((((hasDerivAt_id' time).add_const depth).const_mul gain).exp.const_mul (-airyX (-depth) / 2)).congr_deriv
    unfold shift
    ring
  refine ⟨fun time => airyX time + shift time, fun time => time + airyX time ^ 2 / 2 + gain * shift time, ?_,
    lt_add_of_pos_right _ (positive _), fun time mem => (reg _ mem).add (change time), ?_, ?_⟩
  · simp only [shift, neg_add_cancel, mul_zero, Real.exp_zero, mul_one]
    linarith [negative_on_left (neg_nonpos.mpr pos.le)]
  · intro time mem
    have first := (reg _ mem).continuousAt
    have second := (change time).continuousAt
    fun_prop
  intro time mem
  have below : gain < airyX time := (sub_lt_self _ one_pos).trans_le (least mem)
  dsimp only
  nlinarith [mul_lt_mul_of_pos_right below (positive time), sq_nonneg (shift time)]

theorem airy_gap (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 < depth) :
    ∃ initial > airyX 0, ∀ᶠ data : Plane in 𝓝 (0, 0), ∀ path : ℝ → ℝ,
      EquationOn fast slow fold (inner data.1 data.2) path (Icc (-depth) 0) →
      0 ≤ path (-depth) → initial < path 0 := by
  obtain ⟨curve, rate, start, gap, diff, cont, strict⟩ := strict_airy_lower pos
  let good := {input : Plane × ℝ | rate input.2 <
    slope fast slow fold (inner input.1.1 input.1.2) input.2 (curve input.2)}
  have near : {(0, 0)} ×ˢ Icc (-depth) 0 ⊆ interior good := by
    rintro ⟨pair, time⟩ ⟨first, mem⟩
    change pair = (0, 0) at first
    subst pair
    have continuous : ContinuousAt (fun input : Plane × ℝ => slope fast slow fold
        (inner input.1.1 input.1.2) input.2 (curve input.2)) ((0, 0), time) := by
      have valid : (inner 0 0, graph curve time) ∈ domain slow fold := by
        change 0 < speed slow fold (inner 0 0) (curve time)
        rw [Passage.inner, zero_speed units]
        exact one_pos
      have smooth := (rhs_smooth shape control).continuousOn.continuousAt ((domain_open control).mem_nhds valid)
      have regular := (diff time mem).continuousAt
      have maps : ContinuousAt (fun input : Plane × ℝ => (inner input.1.1 input.1.2, graph curve input.2))
          ((0, 0), time) := by unfold graph Passage.inner; fun_prop
      exact smooth.snd.comp (f := fun input : Plane × ℝ => (inner input.1.1 input.1.2, graph curve input.2)) maps
    have first : ContinuousAt (fun input : Plane × ℝ => rate input.2) ((0, 0), time) :=
      (cont _ mem).comp (f := Prod.snd) continuousAt_snd
    refine mem_interior_iff_mem_nhds.mpr (first.tendsto.eventually_lt continuous.tendsto ?_)
    simpa only [Passage.inner, zero_width shape units, zero_add, one_mul] using strict time mem
  obtain ⟨params, _, opened, _, included, covers, bound⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc isOpen_interior near
  refine ⟨curve 0, gap, ?_⟩
  filter_upwards [opened.mem_nhds (included (mem_singleton _))] with data inside path equation nonneg
  apply sub_neg.mp
  apply stays_negative (func := fun time => curve time - path time) (neg_nonpos.mpr pos.le)
    ((HasDerivAt.continuousOn diff).sub (HasDerivAt.continuousOn equation)) (sub_neg.mpr (start.trans_le nonneg))
  intro time mem eq
  change deriv (curve - path) time < 0
  rw [((diff time mem).sub (equation time mem)).deriv, ← sub_eq_zero.mp eq]
  exact sub_neg.mpr (interior_subset (bound (a := (data, time)) ⟨inside, covers mem⟩))

end LongestPeriod.Competitor
