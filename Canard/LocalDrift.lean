module

public import Canard.ShallowSolved

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Varying

variable {Index : Type*} {along : Filter Index} {base widths sizes : Index → ℝ}
  {values : Index × ℝ → ℝ} {gain : ℝ}

def tests (along : Filter Index) (base : Index → ℝ) : Filter (Index × ℝ) :=
  along.bind fun idx => (𝓝[≠] (base idx)).map (Prod.mk idx)

def origin (base : Index → ℝ) (test : Index × ℝ) := (test.1, base test.1)

def step (base : Index → ℝ) (test : Index × ℝ) := test.2 - base test.1

def Response (along : Filter Index) (base : Index → ℝ) (values : Index × ℝ → ℝ) (gain : ℝ) :=
  Drift (tests along base) (step base) (values ∘ origin base) values gain

theorem eventually {prop : Index × ℝ → Prop} : (∀ᶠ test in tests along base, prop test) ↔
    ∀ᶠ idx in along, ∀ᶠ value in 𝓝[≠] base idx, prop (idx, value) := by
  simp only [tests, eventually_bind, eventually_map]

theorem source (base : Index → ℝ) : Tendsto Prod.fst (tests along base) along := by
  rw [tendsto_iff_forall_eventually_mem]
  intro domain mem
  exact eventually.mpr ((eventually_mem_set.mpr mem).mono fun _ inside => Eventually.of_forall fun _ => inside)

theorem both {prop : Index × ℝ → Prop} (near : ∀ᶠ idx in along, ∀ᶠ level in 𝓝 (base idx), prop (idx, level)) :
    ∀ᶠ test in tests along base, prop (origin base test) ∧ prop test := by
  apply eventually.mpr
  filter_upwards [near] with idx good
  exact (good.mono fun _ now => ⟨good.self_of_nhds, now⟩).filter_mono nhdsWithin_le_nhds

theorem limit_iff {samples : Index × ℝ → ℝ} {targets : Index → ℝ}
    (within : ∀ᶠ idx in along, Tendsto (fun value => samples (idx, value)) (𝓝[≠] base idx) (𝓝 (targets idx))) :
    Tendsto samples (tests along base) (𝓝 gain) ↔ Tendsto targets along (𝓝 gain) := by
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
  constructor
  · intro limit radius pos
    filter_upwards [within, eventually.mp (limit _ (half_pos pos))] with idx inner bound
    obtain ⟨_, left, right⟩ := ((Metric.tendsto_nhds.mp inner _ (half_pos pos)).and bound).exists
    rw [dist_comm] at left
    exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add left right).trans_eq (add_halves _))
  intro limit radius pos
  apply eventually.mpr
  filter_upwards [within, limit _ (half_pos pos)] with idx inner bound
  filter_upwards [Metric.tendsto_nhds.mp inner _ (half_pos pos)] with value close
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add close bound).trans_eq (add_halves _))

theorem limit (cont : ∀ᶠ idx in along, ContinuousAt (fun value => values (idx, value)) (base idx))
    (center : Tendsto (fun idx => values (idx, base idx)) along (𝓝 gain)) :
    Tendsto values (tests along base) (𝓝 gain) :=
  (limit_iff (targets := fun idx => values (idx, base idx))
    (cont.mono fun _ reg => reg.tendsto.mono_left nhdsWithin_le_nhds)).mpr center

theorem drift_iff (regular : ∀ᶠ idx in along, DifferentiableAt ℝ (fun value => values (idx, value)) (base idx)) :
    Drift (tests along base) (fun test => step base test * sizes test.1) (values ∘ origin base) values gain ↔
      Tendsto (fun idx => deriv (fun value => values (idx, value)) (base idx) / sizes idx) along (𝓝 gain) := by
  apply limit_iff
  filter_upwards [regular] with idx diff
  exact (diff.hasDerivAt.tendsto_slope.div_const (sizes idx)).congr fun value => by
    rw [slope_def_field, div_div]; rfl

theorem response_iff (regular : ∀ᶠ idx in along, DifferentiableAt ℝ (fun value => values (idx, value)) (base idx)) :
    Response along base values gain ↔
      Tendsto (fun idx => deriv (fun value => values (idx, value)) (base idx)) along (𝓝 gain) := by
  simpa only [Response, mul_one, div_one] using drift_iff (sizes := fun _ => 1) (gain := gain) regular

theorem close (reg : ∀ᶠ idx in along, ContinuousAt (fun value => values (idx, value)) (base idx))
    (pos : ∀ᶠ idx in along, 0 < sizes idx) :
    ∀ᶠ test in tests along base, |values test - values (origin base test)| ≤ sizes test.1 := by
  apply eventually.mpr
  filter_upwards [reg, pos] with idx cont good
  exact ((Metric.tendsto_nhds.mp cont.tendsto _ good).mono fun _ bound =>
    (Real.dist_eq _ _).symm.le.trans bound.le).filter_mono nhdsWithin_le_nhds

theorem paired {curve speed : ℝ → ℝ} {cut root level : ℝ}
    (station : Branch.Station curve speed cut root level) (sample : Branch.Sample (Index × ℝ))
    (small : Tendsto widths along (𝓝[>] 0))
    (runs : ∀ᶠ idx in along, ∀ᶠ value in 𝓝 (base idx), station.Run (widths idx ^ 3) (sample.bias (idx, value))
      (sample.entry (idx, value)) (sample.initial (idx, value)) (sample.path (idx, value)) (sample.stop (idx, value)))
    (tiny : Tendsto sample.bias (tests along base) (𝓝 0))
    (bias : Drift (tests along base) (fun test => step base test * widths test.1 ^ 3)
      (sample.bias ∘ origin base) sample.bias 0)
    (arrive : Tendsto sample.entry (tests along base) (𝓝 level))
    (reg : ∀ᶠ idx in along, ContinuousAt (fun value => sample.entry (idx, value)) (base idx))
    (entry : Response along base sample.entry gain) (initial : Response along base sample.initial 0) :
    Branch.Paired (tests along base) station (widths ∘ Prod.fst) (step base)
      (sample.pull (origin base)) sample gain := by
  have thin := small.comp (source base)
  refine ⟨thin, arrive, tiny, ?_, bias, entry, initial⟩
  have valid := both (prop := fun test => station.Run (widths test.1 ^ 3) (sample.bias test) (sample.entry test)
    (sample.initial test) (sample.path test) (sample.stop test)) runs
  have tight := close reg (small.eventually self_mem_nhdsWithin)
  have fits := close reg (sizes := fun idx => station.length - sample.stop (idx, base idx))
    (runs.mono fun _ run => sub_pos.mpr run.self_of_nhds.inside.2)
  have short := ((thin.mono_right nhdsWithin_le_nhds).const_mul 2).eventually_le_const
    (show 2 * (0 : ℝ) < station.delay by simpa using station.window.long)
  have down := (Branch.cube_pos_limit thin).eventually (station.box.negative_velocity (half_pos station.window.long))
  have bound := tiny.abs.eventually_le_const (show |(0 : ℝ)| < station.small by simpa using station.box.positive)
  have prev : Tendsto (sample.bias ∘ origin base) (tests along base) (𝓝 0) := by
    have dist := (bias.shrink (Branch.cube_pos_limit thin))
    have smallStep : Tendsto (step base) (tests along base) (𝓝 0) := by
      apply limit (base := base)
      · exact Eventually.of_forall fun _ => continuousAt_id.sub continuousAt_const
      simpa [step] using (tendsto_const_nhds (x := (0 : ℝ)) (f := along))
    have correction := tiny.sub (Tendsto.mul dist smallStep)
    rw [zero_mul, sub_zero] at correction
    apply correction.congr'
    apply eventually.mpr
    filter_upwards with idx
    filter_upwards [self_mem_nhdsWithin] with value ne
    simp only [step, div_mul_cancel₀ _ (sub_ne_zero.mpr (show value ≠ base idx from ne)), sub_sub_cancel]
  have modest := prev.abs.eventually_le_const (show |(0 : ℝ)| < station.small by simpa using station.box.positive)
  filter_upwards [thin.eventually self_mem_nhdsWithin, valid, modest, bound, short, down, tight, fits]
    with test pos good before after length descent near enough
  refine ⟨pow_pos pos 3, pos, length, before, after, good.1, good.2, near, ?_, descent⟩
  exact (add_comm _ _).le.trans (le_sub_iff_add_le.mp ((le_abs_self _).trans enough))

end LongestPeriod.Varying
