module

public import Canard.TurnEstimates

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

structure Sample where
  eps : ℝ
  bias : ℝ
  center : ℝ
  duration : ℝ
  peak : ℝ
  west : ℝ
  east : ℝ
  path : ℝ → Plane

def Sample.minimum (sample : Sample) := abscissa sample.path sample.west
def Sample.maximum (sample : Sample) := abscissa sample.path sample.east
def Sample.top (sample : Sample) := altitude sample.path sample.peak
def Sample.bottom (sample : Sample) := altitude sample.path 0
def Sample.trace (sample : Sample) := range sample.path
def Sample.period (sample : Sample) := sample.eps * sample.duration

structure Valid (fast slow : ℝ → ℝ) (lower upper : ℝ) (sample : Sample) : Prop where
  member : sample.bias ∈ Icc lower upper
  turns : Turns fast slow sample.eps sample.bias sample.center sample.duration sample.peak sample.west sample.east sample.path

structure Family (along : Filter Sample) (fast slow : ℝ → ℝ) (fold height lower upper : ℝ) : Prop where
  shape : H1 fast fold height
  control : H2 slow fold lower upper
  small : Tendsto Sample.eps along (𝓝[>] 0)
  valid : ∀ᶠ sample in along, Valid fast slow lower upper sample

structure Cluster (along : Filter Sample) (fast slow : ℝ → ℝ) (fold height lower upper center west east top : ℝ) : Prop
    extends Family along fast slow fold height lower upper where
  root : Tendsto Sample.center along (𝓝 center)
  first : Tendsto Sample.minimum along (𝓝 west)
  last : Tendsto Sample.maximum along (𝓝 east)
  peak : Tendsto Sample.top along (𝓝 top)

variable {fast slow : ℝ → ℝ} {eps bias center fold height lower upper duration west east top : ℝ}
  {trace : Set Plane} {along sub : Filter Sample}

theorem sample_exists (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < eps)
    (member : bias ∈ Icc lower upper) (cycle : Cycle (field fast slow eps bias) trace duration) :
    ∃ sample, Valid fast slow lower upper sample ∧ sample.eps = eps ∧ sample.bias = bias ∧
      sample.trace = trace ∧ sample.duration = duration := by
  obtain ⟨curve, peak, first, last, image, turns⟩ := turns_exist shape control positive member
    (control.equilibrium_at member) cycle
  exact ⟨⟨eps, bias, _, duration, peak, first, last, curve⟩, ⟨member, turns⟩, rfl, rfl, image, rfl⟩

namespace Family
variable (family : Family along fast slow fold height lower upper)
include family

theorem refine (finer : sub ≤ along) : Family sub fast slow fold height lower upper :=
  ⟨family.shape, family.control, family.small.mono_left finer, family.valid.filter_mono finer⟩

theorem bounds : ∃ size > 0, ∃ low > 0, ∃ high > 0, ∀ᶠ sample in along,
    Cage fast slow sample.eps sample.bias sample.center size low high sample.path ∧
    Estimates fast fold height sample.center sample.peak sample.west sample.east (overshoot size high sample.eps) sample.path := by
  obtain ⟨size, large, low, positive, high, big, ready⟩ := uniform_estimates family.shape family.control
  refine ⟨size, large, low, positive, high, big, ?_⟩
  filter_upwards [family.valid, family.small.eventually ready] with sample valid all
  exact all sample.bias valid.member _ _ _ _ _ _ valid.turns

theorem bottom_limit : Tendsto Sample.bottom along (𝓝 0) := by
  obtain ⟨size, _, _, _, high, _, ready⟩ := family.bounds
  have error := (overshoot_limit size high).comp family.small
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero, Function.comp_apply] using error.neg) tendsto_const_nhds
    (ready.mono fun _ ok => ok.2.base.1) (ready.mono fun _ ok => ok.2.base.2.le)

end Family

namespace Cluster
variable (limits : Cluster along fast slow fold height lower upper center west east top)
include limits

theorem refine (finer : sub ≤ along) : Cluster sub fast slow fold height lower upper center west east top :=
  ⟨limits.toFamily.refine finer, limits.root.mono_left finer, limits.first.mono_left finer,
    limits.last.mono_left finer, limits.peak.mono_left finer⟩

theorem bias_limit : Tendsto Sample.bias along (𝓝 (slow center)) :=
  ((limits.control.smooth.continuous.tendsto _).comp limits.root).congr' (limits.valid.mono fun _ ok => ok.turns.root)

variable [along.NeBot]

theorem center_location : center ∈ Ioc fold 0 := by
  have member := isClosed_Icc.mem_of_tendsto limits.bias_limit (limits.valid.mono fun _ ok => ok.member)
  refine ⟨(limits.control.center_properties member rfl).1, ?_⟩
  obtain ⟨size, _, _, _, high, _, ready⟩ := limits.bounds
  have small := le_of_tendsto_of_tendsto ((limits.shape.smooth.continuous.tendsto _).comp
    (limits.root.max (tendsto_const_nhds (x := (0 : ℝ))))) ((overshoot_limit size high).comp limits.small)
    (ready.mono fun _ ok => ok.2.centerBound.le)
  by_contra! pos
  rw [max_eq_left pos.le] at small
  exact (limits.shape.right_mono le_rfl pos.le pos).not_ge (small.trans_eq limits.shape.bottom.symm)

theorem location : west ≤ center ∧ 0 ≤ east ∧ fast center ≤ top ∧ top ≤ height := by
  obtain ⟨size, _, _, _, high, _, ready⟩ := limits.bounds
  have error := (overshoot_limit size high).comp limits.small
  have le := le_of_tendsto_of_tendsto limits.peak (error.const_add height) (ready.mono fun _ ok => ok.2.top)
  exact ⟨le_of_tendsto_of_tendsto limits.first limits.root (limits.valid.mono fun _ ok => ok.turns.first.le),
    ge_of_tendsto limits.last (ready.mono fun _ ok => ok.2.right.le),
    le_of_tendsto_of_tendsto ((limits.shape.smooth.continuous.tendsto _).comp limits.root) limits.peak
      (limits.valid.mono fun _ ok => ok.turns.above.le), by simpa using le⟩

theorem west_height : fast west ∈ Icc 0 top := by
  have limit := (limits.shape.smooth.continuous.tendsto _).comp limits.first
  exact ⟨le_of_tendsto_of_tendsto limits.bottom_limit limit (limits.valid.mono fun _ ok =>
    (ok.turns.levels _).1.trans_eq ok.turns.west_level), le_of_tendsto_of_tendsto limit limits.peak
    (limits.valid.mono fun _ ok => ok.turns.west_level.symm.trans_le (ok.turns.levels _).2)⟩

theorem upper_height : top = max (fast center) (fast east) := by
  obtain ⟨size, _, _, _, high, _, ready⟩ := limits.bounds
  have first := (limits.shape.smooth.continuous.tendsto _).comp limits.root
  have last := (limits.shape.smooth.continuous.tendsto _).comp limits.last
  have error := (overshoot_limit size high).comp limits.small
  have le := le_of_tendsto_of_tendsto limits.peak ((first.max last).add error) (ready.mono fun _ ok => ok.2.upperHeight)
  exact le_antisymm (by simpa using le) (max_le limits.location.2.2.1
    (le_of_tendsto_of_tendsto last limits.peak (limits.valid.mono fun _ ok =>
      ok.turns.east_level.symm.trans_le (ok.turns.levels _).2)))

theorem peak_height : top = if west < fold then height else fast west := by
  obtain ⟨size, _, _, _, high, _, ready⟩ := limits.bounds
  rcases lt_trichotomy west fold with before | same | after
  · rw [ite_eq_left before]
    exact le_antisymm limits.location.2.2.2 (ge_of_tendsto limits.peak
      ((ready.and (limits.first.eventually_lt_const before)).mono fun _ ok => (ok.1.2.highWest ok.2).le))
  · rw [ite_eq_right same.not_lt, same, limits.shape.top]
    exact le_antisymm limits.location.2.2.2 (limits.shape.top.symm.trans_le
      (same ▸ limits.west_height.2 : fast fold ≤ top))
  rw [ite_eq_right after.not_gt]
  have error := (overshoot_limit size high).comp limits.small
  have le := le_of_tendsto_of_tendsto limits.peak (((limits.shape.smooth.continuous.tendsto _).comp
    limits.first).add (error.const_mul 2)) ((ready.and (limits.first.eventually_const_lt after)).mono fun _ ok =>
      ok.1.2.upperWest ok.2.le)
  exact le_antisymm (by simpa using le) limits.west_height.2

end Cluster
end LongestPeriod.Competitor
