module

public import Canard.BranchPhysical

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

structure Station (curve speed : ℝ → ℝ) (cut root level : ℝ) where
  lo : ℝ
  hi : ℝ
  small : ℝ
  large : ℝ
  delay : ℝ
  length : ℝ
  radius : ℝ
  box : Box curve speed lo hi small large
  window : Window curve lo hi cut level delay length radius
  inner : root ∈ Ioo cut hi
  exactLevel : curve root = level

variable {curve speed fast slow : ℝ → ℝ} {fold height lower upper cut root level scale eps radius side : ℝ}

theorem Strip.station {lo hi : ℝ} (strip : Strip curve speed lo hi) (inside : cut ∈ Ioo lo hi)
    (inner : root ∈ Ioo cut hi) (eq : curve root = level) : Nonempty (Station curve speed cut root level) := by
  obtain ⟨small, large, box⟩ := strip.box
  have member : root ∈ Icc lo hi := ⟨(inside.1.trans inner.1).le, inner.2.le⟩
  obtain ⟨delay, length, radius, window⟩ := strip.window inside
    ((strip.mono (Ioo_subset_Icc_self inside) member inner.1).trans_eq eq)
    (eq.symm.trans_lt (strip.mono member (right_mem_Icc.mpr strip.order.le) inner.2))
  exact ⟨lo, hi, small, large, delay, length, radius, box, window, inner, eq⟩

theorem right_station (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : 0 < cut) (short : cut < right fast height) :
    Nonempty (Station fast slow cut (right fast height) height) := by
  obtain ⟨far, after, above⟩ := shape.right_witness
  obtain ⟨nonneg, eq⟩ := shape.right_spec (right_mem_Icc.mpr shape.positive.le)
  have inner := (shape.right_mono.lt_iff_lt nonneg after.le).mp (eq.trans_lt above)
  have left := half_lt_self pos
  have right := short.trans inner
  exact (right_strip shape control (half_pos pos) (left.trans right)).station ⟨left, right⟩ ⟨short, inner⟩ eq

theorem middle_station (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (inside : level ∈ Ioo 0 height) (pos : 0 < cut) (short : cut < -middle fast fold level) :
    Nonempty (Station (mirror fast) (reverseSpeed slow) cut (-middle fast fold level) level) := by
  obtain ⟨far, after, before⟩ := exists_between (neg_lt_neg (shape.interior inside).2.1.1)
  have left := half_lt_self pos
  have right := short.trans after
  have strip : Strip (mirror fast) (reverseSpeed slow) (cut / 2) far :=
    middle_strip shape control (half_pos pos) (left.trans right) before
  exact strip.station ⟨left, right⟩ ⟨short, after⟩ (by
    rw [mirror, neg_neg]; exact (shape.middle_spec (Ioo_subset_Icc_self inside)).2)

theorem right_principal (shape : H1 fast fold height) (control : H2 slow fold lower upper) (pos : 0 < cut) :
    refSlope fast slow 0 cut = Central.principal fast slow (1 * cut) := by
  rw [one_mul, refSlope, sub_zero, div_eq_iff (shape.right_sign pos).ne', mul_comm]
  exact (Central.principal_identity shape control (shape.negative.trans pos)).symm

theorem middle_principal (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (pos : 0 < cut) (short : fold < -cut) :
    refSlope (mirror fast) (reverseSpeed slow) 0 cut = Central.principal fast slow (-1 * cut) := by
  have diff : deriv (mirror fast) cut = -deriv fast (-cut) := by
    change deriv (fast ∘ Neg.neg) cut = _
    rw [((shape.diff (-cut)).hasDerivAt.comp cut (hasDerivAt_id' cut).neg).deriv]
    simp
  rw [neg_one_mul, refSlope, reverseSpeed, diff, sub_zero, neg_div_neg_eq,
    div_eq_iff (shape.mid_sign ⟨short, neg_lt_zero.mpr pos⟩).ne, mul_comm]
  exact (Central.principal_identity shape control short).symm

abbrev Station.Run (station : Station curve speed cut root level) (eps bias entry initial : ℝ)
    (path : ℝ → ℝ) (stop : ℝ) :=
  Arrival curve speed eps bias entry initial station.lo station.hi cut station.delay station.length path stop

def Station.Accepts (station : Station curve speed cut root level) (entry initial : ℝ) :=
  |entry - level| ≤ station.radius ∧ initial ∈ Ioc cut station.hi

theorem Station.transfer (station : Station curve speed cut root level) (unit : |side| = 1)
    (eq : refSlope curve speed 0 cut = Central.principal fast slow (side * cut)) (scale : ℝ) (good : 0 < radius) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, scale * eps ≤ station.small ∧ ∀ (entries starts : ℝ → ℝ),
      ContinuousOn entries (Central.window scale eps) → ContinuousOn starts (Central.window scale eps) →
      (∀ bias ∈ Central.window scale eps, station.Accepts (entries bias) (starts bias)) →
      ∃ (paths : ℝ → ℝ → ℝ) (stops : ℝ → ℝ),
        Central.EndData fast slow cut scale radius eps side
          (fun bias => datum curve eps (entries bias) cut (stops bias)) ∧
        ∀ bias ∈ Central.window scale eps,
          station.Run eps (side * bias) (entries bias) (starts bias) (paths bias) (stops bias) := by
  have small := station.box.positive
  have diff := station.box.rises _ (Ioo_subset_Icc_self station.window.inside)
  have approach : Tendsto (fun eps : ℝ => eps) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have atZero : Tendsto (fun eps : ℝ => scale * eps) (𝓝[>] 0) (𝓝 0) := by
    simpa using approach.const_mul scale
  have bound : Tendsto (fun eps : ℝ => errorSize station.small station.large * eps +
      scale * eps / deriv curve cut) (𝓝[>] 0) (𝓝 0) := by
    simpa using (approach.const_mul (errorSize station.small station.large)).add (atZero.div_const (deriv curve cut))
  filter_upwards [station.box.transfer (Index := ℝ) station.window, atZero.eventually (ge_mem_nhds small),
    bound.eventually (gt_mem_nhds good)] with eps transfer tiny strict
  refine ⟨tiny, ?_⟩
  intro entries starts continuous startCont valid
  have scaled (bias : ℝ) (mem : bias ∈ Central.window scale eps) : |side * bias| ≤ scale * eps := by
    rw [abs_mul, unit, one_mul]; exact abs_le.mpr mem
  obtain ⟨paths, stops, _, cont, results⟩ := transfer _ (fun bias => side * bias) entries starts
    (by fun_prop) continuous startCont (fun _ mem => (scaled _ mem).trans tiny)
    (fun _ mem => (valid _ mem).1) (fun _ mem => (valid _ mem).2)
  refine ⟨paths, stops, ⟨cont, ?_⟩, fun _ mem => (results _ mem).1⟩
  intro bias mem
  rw [← eq]
  apply lt_of_le_of_lt _ strict
  refine (abs_sub_le _ (refSlope curve speed (side * bias) cut) _).trans (add_le_add (results _ mem).2 ?_)
  rw [refSlope, refSlope, ← sub_div, sub_zero, sub_right_comm, sub_self, zero_sub, abs_div, abs_neg, abs_of_pos diff]
  exact div_le_div_of_nonneg_right (scaled _ mem) diff.le

end LongestPeriod.Branch
