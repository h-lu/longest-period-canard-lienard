module

public import Canard.ExitTime

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Passage

variable {fast slow first second : ℝ → ℝ} {fold height lower upper delta bias bound initial stop finish : ℝ}

theorem Departure.unique (left : Departure fast slow fold delta bias bound initial stop first)
    (right : Departure fast slow fold delta bias bound initial finish second)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (box : ExitBox fast slow fold delta bias bound) :
    stop = finish ∧ EqOn first second (Icc 0 stop) := by
  have early := Icc_subset_Icc_right (b := (0 : ℝ)) (min_le_left stop finish)
  have late := Icc_subset_Icc_right (b := (0 : ℝ)) (min_le_right stop finish)
  have same := box.agree (path := first) (other := second) shape control (le_min left.pos.le right.pos.le)
    (fun _ mem => left.equation _ (early mem)) (fun _ mem => right.equation _ (late mem))
    (fun _ mem => left.bounded (early mem)) (fun _ mem => right.bounded (late mem)) (left.first.trans right.first.symm)
  have order : stop = finish := by
    rcases lt_trichotomy stop finish with short | eq | long
    · have hit := same (show stop ∈ Icc 0 (min stop finish) from ⟨left.pos.le, le_min le_rfl short.le⟩)
      have lt := right.rising ⟨left.pos.le, short.le⟩ (right_mem_Icc.mpr right.pos.le) short
      exact (lt.ne (hit.symm.trans (left.last.trans right.last.symm))).elim
    · exact eq
    · have hit := same (show finish ∈ Icc 0 (min stop finish) from ⟨right.pos.le, le_min long.le le_rfl⟩)
      have lt := left.rising ⟨right.pos.le, long.le⟩ (right_mem_Icc.mpr left.pos.le) long
      exact (lt.ne (hit.trans (right.last.trans left.last.symm))).elim
  rw [← order, min_self] at same
  exact ⟨order, same⟩

def ExitAccuracy (fast slow : ℝ → ℝ) (fold radius delta bias initial pole tolerance : ℝ) : Prop :=
  ∃ stop path, Departure fast slow fold delta bias (radius / delta) initial stop path ∧
    |stop - pole| < tolerance ∧ |elapsed slow fold delta bias path 0 stop - pole| < tolerance ∧
    ∀ finish other, Departure fast slow fold delta bias (radius / delta) initial finish other →
      stop = finish ∧ EqOn path other (Icc 0 stop)

theorem uniform_exit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (basis : Airy.Basis) :
    ∃ size > 0, ∀ radius ∈ Ioc 0 size, ∀ window : Set ℝ, IsCompact window → ∀ factor : ℝ,
      ∀ tolerance > 0, ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ initial ∈ window, ∀ bias : ℝ, |bias| ≤ factor * delta ^ 3 →
        ExitAccuracy fast slow fold radius delta bias initial (basis.exitMap initial) tolerance := by
  obtain ⟨size, pos, works⟩ := exit_boxes shape control units
  refine ⟨size, pos, ?_⟩
  intro radius range window compact factor tolerance small
  let bad := fun delta (pair : Plane) => pair.1 ∈ window ∧ |pair.2| ≤ factor * delta ^ 3 ∧
    ¬ ExitAccuracy fast slow fold radius delta pair.2 pair.1 (basis.exitMap pair.1) tolerance
  by_contra absent
  have often : ∃ᶠ delta in 𝓝[>] (0 : ℝ), ∃ pair, bad delta pair := by
    apply (not_eventually.mp absent).mono
    intro delta fail
    push Not at fail
    obtain ⟨initial, mem, bias, bound, fails⟩ := fail
    exact ⟨(initial, bias), mem, bound, fails⟩
  let sub := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {delta | ∃ pair, bad delta pair}
  have nontrivial : sub.NeBot := frequently_iff_neBot.mp often
  have available : ∀ᶠ delta in sub, ∃ pair, bad delta pair :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ member => member)
  obtain ⟨pairs, selected⟩ := eventually_select available
  let initials := fun delta => (pairs delta).1
  let biases := fun delta => (pairs delta).2
  obtain ⟨initial, _, fine, finer, ne, converges⟩ := compact_selection (values := initials) compact
    (selected.mono fun _ data => data.1)
  have here : Tendsto id fine (𝓝[>] (0 : ℝ)) := tendsto_id.mono_left (finer.trans inf_le_left)
  have positive : ∀ᶠ delta in fine, 0 < delta := here.eventually eventually_mem_nhdsWithin
  have tiny := here.mono_right nhdsWithin_le_nhds
  have high := (tiny.pow 3).const_mul factor
  rw [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] at high
  have low := high.neg
  rw [neg_zero] at low
  have chosen := selected.filter_mono finer
  have biasSmall : Tendsto biases fine (𝓝 0) := low.squeeze' high
    (chosen.mono fun _ data => (abs_le.mp data.2.1).1) (chosen.mono fun _ data => (abs_le.mp data.2.1).2)
  have sizes := biasSmall.abs
  rw [abs_zero] at sizes
  have boxes : ∀ᶠ delta in fine, ExitBox fast slow fold delta (biases delta) (radius / delta) := by
    filter_upwards [positive, sizes.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4)] with delta width near
    exact works _ _ _ width ((mul_div_cancel₀ _ width.ne').trans_le range.2) near.le
  have far : Tendsto (fun delta => radius / delta) fine atTop := by
    simp only [div_eq_mul_inv]
    exact here.inv_tendsto_nhdsGT_zero.const_mul_atTop range.1
  have existsExit : ∀ᶠ delta in fine, ∃ path : ℝ → ℝ, ∃ stop,
      Departure fast slow fold delta (biases delta) (radius / delta) (initials delta) stop path := by
    filter_upwards [boxes, far.eventually_ge_atTop (|initial| + 1),
      converges.abs.eventually_lt_const (lt_add_one |initial|)] with delta box large near
    exact departure_exists shape control box (near.trans_le large)
  obtain ⟨paths, exits⟩ := eventually_select existsExit
  obtain ⟨stops, solutions⟩ := eventually_select exits
  have family : ExitFamily fine fast slow fold id biases (fun delta => radius / delta) initials stops paths :=
    ⟨positive, tiny, biasSmall, far, boxes, solutions⟩
  have start : Tendsto initials fine (𝓝 (basis.trajectory initial 0)) := by rwa [basis.trajectory_initial]
  have model := trajectory_pole basis initial
  have prediction := (basis.exit_smooth.continuous.tendsto initial).comp converges
  have heightError := (family.stop_limit shape control units model start).sub prediction
  have timeError := (family.elapsed_limit shape control units model start).sub prediction
  rw [sub_self] at heightError timeError
  obtain ⟨delta, fail, sol, box, heightBound, timeBound⟩ := (chosen.and (solutions.and (boxes.and
    ((Metric.tendsto_nhds.mp heightError _ small).and (Metric.tendsto_nhds.mp timeError _ small))))).exists
  rw [Real.dist_eq, sub_zero] at heightBound timeBound
  exact fail.2.2 ⟨_, _, sol, heightBound, timeBound, fun _ _ other => sol.unique other shape control box⟩

end LongestPeriod.Passage
