module

public import Canard.PositiveWindow
public import Canard.CrossingSegment

@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace LongestPeriod.Passage

variable {Index : Type*} {along : Filter Index} {fast slow reference : ℝ → ℝ}
  {fold height lower upper cut pole : ℝ} {deltas biases bounds initials stops : Index → ℝ}
  {paths : Index → ℝ → ℝ}

structure ExitFamily (along : Filter Index) (fast slow : ℝ → ℝ) (fold : ℝ)
    (deltas biases bounds initials stops : Index → ℝ) (paths : Index → ℝ → ℝ) : Prop where
  positive : ∀ᶠ idx in along, 0 < deltas idx
  small : Tendsto deltas along (𝓝 0)
  biasSmall : Tendsto biases along (𝓝 0)
  large : Tendsto bounds along atTop
  boxes : ∀ᶠ idx in along, ExitBox fast slow fold (deltas idx) (biases idx) (bounds idx)
  solutions : ∀ᶠ idx in along, Departure fast slow fold (deltas idx) (biases idx) (bounds idx)
    (initials idx) (stops idx) (paths idx)

theorem departures (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ radius > 0, ∀ (deltas biases bounds initials : Index → ℝ) (initial : ℝ),
      (∀ᶠ idx in along, 0 < deltas idx) → Tendsto deltas along (𝓝 0) → Tendsto biases along (𝓝 0) →
      Tendsto bounds along atTop → (∀ᶠ idx in along, deltas idx * bounds idx ≤ radius) →
      Tendsto initials along (𝓝 initial) → ∃ stops paths,
        ExitFamily along fast slow fold deltas biases bounds initials stops paths := by
  obtain ⟨radius, pos, works⟩ := exit_boxes shape control units
  refine ⟨radius, pos, ?_⟩
  intro deltas biases bounds initials initial positive small biasSmall large fits starts
  have boxes : ∀ᶠ idx in along, ExitBox fast slow fold (deltas idx) (biases idx) (bounds idx) := by
    have tiny := biasSmall.abs
    rw [abs_zero] at tiny
    filter_upwards [positive, fits, tiny.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4)]
      with idx width room bias
    exact works _ _ _ width room bias.le
  have exits : ∀ᶠ idx in along, ∃ path : ℝ → ℝ, ∃ stop, Departure fast slow fold (deltas idx) (biases idx)
      (bounds idx) (initials idx) stop path := by
    filter_upwards [boxes, large.eventually_ge_atTop (|initial| + 1),
      starts.abs.eventually_lt_const (lt_add_one |initial|)] with idx box big near
    exact departure_exists shape control box (near.trans_le big)
  obtain ⟨paths, has⟩ := eventually_select exits
  obtain ⟨stops, solutions⟩ := eventually_select has
  exact ⟨stops, paths, positive, small, biasSmall, large, boxes, solutions⟩

theorem RegularPole.interior (model : RegularPole reference pole)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (small : Tendsto deltas along (𝓝 0)) (biasSmall : Tendsto biases along (𝓝 0))
    (initial : Tendsto initials along (𝓝 (reference 0))) (inside : cut ∈ Ico 0 pole) :
    ∃ candidates : Index → ℝ → ℝ,
      (∀ᶠ idx in along, candidates idx 0 = initials idx ∧ EquationOn fast slow fold
        (inner (deltas idx) (biases idx)) (candidates idx) (Icc 0 cut)) ∧
      TendstoUniformlyOn candidates reference along (Icc 0 cut) ∧ ContinuousOn reference (Icc 0 cut) := by
  obtain ⟨start, neg, regular⟩ := model.regular
  obtain ⟨finish, after, safe⟩ := exists_between inside.2
  have within := Icc_subset_Ioo neg after
  have sub := within.trans Ioo_subset_Icc_self
  have eq : EquationOn fast slow fold (inner 0 0) reference (Icc start finish) := by
    intro time mem
    rw [inner, zero_width shape units, zero_add, one_mul]
    exact regular time (Icc_subset_Ico_right safe mem)
  have positive (time : ℝ) (_ : time ∈ Icc start finish) : 0 < speed slow fold (inner 0 0) (reference time) := by
    rw [inner, zero_speed units]
    exact one_pos
  obtain ⟨curves, solutions, uniform, _⟩ := local_family shape control neg (inside.1.trans_lt after) positive eq
  let data := fun idx => (inner (deltas idx) (biases idx), initials idx)
  have near : Tendsto data along (𝓝 (inner 0 0, reference 0)) :=
    (small.prodMk_nhds (biasSmall.prodMk_nhds tendsto_const_nhds)).prodMk_nhds initial
  refine ⟨curves ∘ data, ?_, ?_, fun _ mem => (eq _ (sub mem)).continuousAt.continuousWithinAt⟩
  · filter_upwards [near.eventually solutions] with idx sol
    exact ⟨sol.1, fun _ mem => sol.2.1 _ (within mem)⟩
  · exact tendstoUniformlyOn_iff.mpr fun _ pos => near.eventually (tendstoUniformlyOn_iff.mp (uniform.mono sub) _ pos)

theorem ExitFamily.tracks (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (model : RegularPole reference pole) (initial : Tendsto initials along (𝓝 (reference 0)))
    (inside : cut ∈ Ico 0 pole) :
    (∀ᶠ idx in along, cut < stops idx) ∧ TendstoUniformlyOn paths reference along (Icc 0 cut) := by
  obtain ⟨curves, solutions, uniform, continuous⟩ := model.interior shape control units family.small
    family.biasSmall initial inside
  obtain ⟨bound, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  have agreement : ∀ᶠ idx in along, cut < stops idx ∧ EqOn (paths idx) (curves idx) (Icc 0 cut) := by
    filter_upwards [solutions, family.solutions, family.boxes, family.large.eventually_ge_atTop (bound + 1),
      tendstoUniformlyOn_iff.mp uniform 1 one_pos] with idx solution departure box large close
    apply departure.matches box shape control inside.1 solution.2 _ solution.1
    intro time member
    have size := dist_triangle (curves idx time) (reference time) 0
    rw [dist_zero_right, dist_zero_right, dist_comm] at size
    rw [← Real.norm_eq_abs]
    linarith [bounded time member, close time member]
  exact ⟨agreement.mono fun _ good => good.1, uniform.congr (agreement.mono fun _ good => good.2.symm)⟩

theorem RegularPole.high (model : RegularPole reference pole) (bound : ℝ) :
    ∃ time ∈ Ico 0 pole, bound < reference time := by
  have positive : ∀ᶠ time in 𝓝[<] pole, 0 < time := (eventually_gt_nhds model.positive).filter_mono nhdsWithin_le_nhds
  obtain ⟨time, above, below, large⟩ := (positive.and (eventually_mem_nhdsWithin.and
    (model.diverges.eventually_gt_atTop bound))).exists
  exact ⟨time, ⟨above.le, below⟩, large⟩

theorem ExitFamily.stop_limit (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (model : RegularPole reference pole) (initial : Tendsto initials along (𝓝 (reference 0))) :
    Tendsto stops along (𝓝 pole) := by
  apply tendsto_order.mpr
  constructor
  · intro bound below
    obtain ⟨time, after, before⟩ := exists_between (max_lt_iff.mpr ⟨model.positive, below⟩)
    have tracks := family.tracks shape control units model initial (show time ∈ Ico 0 pole from
      ⟨(max_lt_iff.mp after).1.le, before⟩)
    exact tracks.1.mono fun _ later => (max_lt_iff.mp after).2.trans later
  · intro bound above
    have gap := sub_pos.mpr above
    obtain ⟨time, inside, large⟩ := model.high (4 / (bound - pole))
    have tracks := family.tracks shape control units model initial inside
    have near := tracks.2.tendsto_at (right_mem_Icc.mpr inside.1)
    filter_upwards [family.solutions, family.boxes, tracks.1, near.eventually_const_lt large]
      with idx departure box before high
    have pos := (by positivity : 0 < 4 / (bound - pole)).trans high
    have tail := departure.tail box ⟨inside.1, before.le⟩ pos
    have tiny : 4 / paths idx time < bound - pole := (div_lt_iff₀ pos).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ gap).mp high)
    linarith [inside.2]

theorem ExitFamily.near_pole (family : ExitFamily along fast slow fold deltas biases bounds initials stops paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (model : RegularPole reference pole) (initial : Tendsto initials along (𝓝 (reference 0)))
    {sub : Filter Index} (finer : sub ≤ along) {levels : Index → ℝ}
    (members : ∀ᶠ idx in sub, levels idx ∈ Icc 0 (stops idx))
    (late : ∀ time ∈ Ico 0 pole, ∀ᶠ idx in sub, time ≤ levels idx) :
    Tendsto (fun idx => paths idx (levels idx)) sub atTop := by
  apply Filter.tendsto_atTop.mpr
  intro bound
  obtain ⟨time, inside, large⟩ := model.high bound
  have tracks := family.tracks shape control units model initial inside
  have near := tracks.2.tendsto_at (right_mem_Icc.mpr inside.1)
  filter_upwards [family.solutions.filter_mono finer, members, late time inside,
    (near.eventually_const_lt large).filter_mono finer] with idx departure member later high
  exact high.le.trans (departure.rising.monotoneOn ⟨inside.1, later.trans member.2⟩ member later)

end LongestPeriod.Passage
