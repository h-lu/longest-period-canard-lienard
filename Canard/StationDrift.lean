module

public import Canard.AlignedFare

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod

variable {Index : Type*} {along : Filter Index} {step start stop first last delta : Index → ℝ} {gain rate : ℝ}

def Drift (along : Filter Index) (step start stop : Index → ℝ) (gain : ℝ) :=
  Tendsto (fun idx => (stop idx - start idx) / step idx) along (𝓝 gain)

theorem Drift.abs (change : Drift along step start stop gain) :
    Tendsto (fun idx => |stop idx - start idx| / |step idx|) along (𝓝 |gain|) := by
  simpa only [abs_div] using (show Tendsto _ _ _ from change).abs

theorem Drift.neg (change : Drift along step start stop gain) :
    Drift along step (fun idx => -start idx) (fun idx => -stop idx) (-gain) := by
  unfold Drift at *
  simpa only [neg_sub_neg, ← neg_div, neg_sub] using change.neg

theorem Drift.add (change : Drift along step start stop gain) (other : Drift along step first last rate) :
    Drift along step (fun idx => start idx + first idx) (fun idx => stop idx + last idx) (gain + rate) := by
  exact (Tendsto.add change other).congr fun idx => by simp only; ring

theorem Drift.const (along : Filter Index) (step values : Index → ℝ) : Drift along step values values 0 := by
  simpa [Drift] using (tendsto_const_nhds (x := (0 : ℝ)) (f := along))

theorem Drift.shrink (change : Drift along (fun idx => step idx * delta idx) start stop gain)
    (small : Tendsto delta along (𝓝[>] 0)) : Drift along step start stop 0 := by
  have limit := Tendsto.mul change (small.mono_right nhdsWithin_le_nhds)
  rw [mul_zero] at limit
  refine limit.congr' ?_
  filter_upwards [small.eventually self_mem_nhdsWithin] with idx pos
  have positive : 0 < delta idx := pos
  rw [← div_div, div_mul_cancel₀ _ positive.ne']

namespace Branch

structure Sample (Index : Type*) where
  bias : Index → ℝ
  entry : Index → ℝ
  initial : Index → ℝ
  path : Index → ℝ → ℝ
  stop : Index → ℝ

variable {curve speed weight : ℝ → ℝ} {cut root level : ℝ} {station : Station curve speed cut root level}
  {source result : Sample Index}

structure Paired (along : Filter Index) (station : Station curve speed cut root level) (delta step : Index → ℝ)
    (source result : Sample Index) (gain : ℝ) : Prop where
  small : Tendsto delta along (𝓝[>] 0)
  near : Tendsto result.entry along (𝓝 level)
  tiny : Tendsto result.bias along (𝓝 0)
  matched : ∀ᶠ idx in along, Aligned station (delta idx ^ 3) (delta idx) (source.bias idx) (result.bias idx)
    (source.entry idx) (result.entry idx) (source.initial idx) (result.initial idx) (source.path idx)
    (result.path idx) (source.stop idx) (result.stop idx)
  center : Drift along (fun idx => step idx * delta idx ^ 3) source.bias result.bias 0
  entry : Drift along step source.entry result.entry gain
  initial : Drift along step source.initial result.initial 0

theorem cube_pos_limit (small : Tendsto delta along (𝓝[>] 0)) :
    Tendsto (fun idx => delta idx ^ 3) along (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (small.mono_right nhdsWithin_le_nhds).pow 3, ?_⟩
  exact (small.eventually self_mem_nhdsWithin).mono fun _ pos => pow_pos pos 3

theorem layer_limit (small : Tendsto delta along (𝓝[>] 0)) (positive : 0 < rate) (order : ℕ) :
    Tendsto (fun idx => Real.exp (-(rate / delta idx ^ 3 * delta idx)) / (delta idx ^ 2) ^ order) along (𝓝 0) := by
  have sq : Tendsto (fun idx => delta idx ^ 2) along (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (small.mono_right nhdsWithin_le_nhds).pow 2, ?_⟩
    exact (small.eventually self_mem_nhdsWithin).mono fun _ pos => pow_pos pos 2
  refine ((Central.exp_flat positive order).comp sq).congr' ?_
  filter_upwards [small.eventually self_mem_nhdsWithin] with idx pos
  have positive : 0 < delta idx := pos
  simp only [Function.comp_apply, show rate / delta idx ^ 3 * delta idx = rate / delta idx ^ 2 by field_simp]

def Station.broad (station : Station curve speed cut root level) (source result : Sample Index) (idx : Index) :=
  station.wide |result.initial idx - source.initial idx| |result.entry idx - source.entry idx|
    |result.bias idx - source.bias idx|

def Station.narrow (station : Station curve speed cut root level) (delta : Index → ℝ) (source result : Sample Index)
    (idx : Index) := station.late (delta idx ^ 3) (delta idx) (station.broad source result idx)
      |result.entry idx - source.entry idx| |result.bias idx - source.bias idx|

namespace Paired
variable (runs : Paired along station delta step source result gain)
include runs

theorem bias : Drift along step source.bias result.bias 0 := runs.center.shrink (cube_pos_limit runs.small)

theorem wide : Tendsto (fun idx => station.broad source result idx / |step idx|) along
    (𝓝 (station.wide 0 |gain| 0)) := by
  have start := runs.initial.abs
  have param := runs.bias.abs
  rw [abs_zero] at start param
  let expr := fun data : ℝ × ℝ × ℝ => station.wide data.1 data.2.1 data.2.2
  have cont : Continuous expr := by unfold expr Station.wide response; fun_prop
  refine ((cont.tendsto (0, |gain|, 0)).comp (start.prodMk_nhds (runs.entry.abs.prodMk_nhds param))).congr ?_
  intro idx
  simp only [Function.comp_apply, expr, Station.broad, Station.wide, response]
  ring

theorem narrow : Tendsto (fun idx => station.narrow delta source result idx / |step idx| / delta idx ^ 3)
    along (𝓝 0) := by
  have flat := layer_limit runs.small station.box.decay_pos 3
  have eps := (cube_pos_limit runs.small).mono_right nhdsWithin_le_nhds
  have start := (runs.wide.mul eps).add (runs.entry.abs.const_mul (station.span / station.small))
  have param := runs.center.abs
  have limit := (((start.const_mul station.large).mul flat).add
    ((param.mul_const (station.span / station.small)).div_const (decay station.small station.large))).div_const station.small
  simp only [abs_zero, zero_mul, mul_zero, zero_div, add_zero] at limit
  refine limit.congr' ?_
  filter_upwards [runs.small.eventually self_mem_nhdsWithin] with idx pos
  have positive : 0 < delta idx := pos
  rw [abs_mul, abs_of_pos (pow_pos positive 3)]
  unfold Station.narrow Station.late response
  simp only [zero_add]
  rw [show (delta idx ^ 2) ^ 3 = (delta idx ^ 3) ^ 2 by ring]
  generalize station.broad source result idx = wide
  generalize Real.exp _ = factor
  field_simp

theorem edge : Tendsto (fun idx => station.edge (delta idx ^ 3) (delta idx) (result.entry idx)) along (𝓝 0) := by
  have flat := layer_limit runs.small station.box.decay_pos 0
  simp only [pow_zero, div_one] at flat
  have eps := (cube_pos_limit runs.small).mono_right nhdsWithin_le_nhds
  have limit := ((((flat.const_mul station.span).add (eps.div_const (decay station.small station.large))).add
    (runs.near.sub_const level).abs).add ((runs.small.mono_right nhdsWithin_le_nhds).const_mul 3)).div_const station.small
  simpa only [Station.edge, sub_self, abs_zero, mul_zero, zero_div, add_zero] using limit

end Paired
end Branch
end LongestPeriod
