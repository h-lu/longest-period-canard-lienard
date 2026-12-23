module

public import Canard.BranchSection

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

def Descends (curve speed : ℝ → ℝ) (lo hi small large delay eps : ℝ) :=
  ∀ bias, |bias| ≤ small → ∀ entry length path, Track curve speed eps bias entry length lo hi path →
  ∀ clock ∈ Icc delay length, velocity curve speed eps bias entry clock (path clock) ≤ -moves small large

variable {curve speed path other : ℝ → ℝ} {eps bias target entry level length initial secondStart : ℝ}
  {lo hi small large cut delay stop finish radius : ℝ}

theorem Arrival.stability (arrival : Arrival curve speed eps bias entry initial lo hi cut delay length path stop)
    (second : Arrival curve speed eps target level secondStart lo hi cut delay length other finish)
    (box : Box curve speed lo hi small large) (long : 0 < delay) (positive : 0 < eps)
    (descend : Descends curve speed lo hi small large delay eps) (tiny : |bias| ≤ small) (near : |target| ≤ small) :
    |stop - finish| ≤ response small large (curve hi - curve lo) eps delay |initial - secondStart|
      |entry - level| |bias - target| / moves small large := by
  have subset := Icc_subset_Icc_left (b := length) long.le
  have one := Ioo_subset_Icc_self arrival.inside
  have two := Ioo_subset_Icc_self second.inside
  have bound := descent_bound (func := path)
    (fun _ mem => (arrival.track.equation _ (subset mem)).differentiableAt)
    (step := moves small large) (fun time mem => by
      rw [(arrival.track.equation _ (subset mem)).deriv]
      exact descend _ tiny _ _ _ arrival.track time mem) one two
  rw [arrival.hit, ← second.hit, abs_sub_comm (other finish)] at bound
  have flow := arrival.track.stability second.track box positive tiny near (subset two)
  rw [arrival.start, second.start] at flow
  rw [le_div_iff₀' box.moves_pos]
  exact (bound.trans flow).trans (response_mono positive box.positive box.large_pos (abs_nonneg _) two.1)

theorem Arrival.datum_stability (arrival : Arrival curve speed eps bias entry initial lo hi cut delay length path stop)
    (second : Arrival curve speed eps target level secondStart lo hi cut delay length other finish)
    (box : Box curve speed lo hi small large) (long : 0 < delay) (positive : 0 < eps)
    (descend : Descends curve speed lo hi small large delay eps) (tiny : |bias| ≤ small) (near : |target| ≤ small) :
    |datum curve eps entry cut stop - datum curve eps level cut finish| ≤
      (response small large (curve hi - curve lo) eps delay |initial - secondStart|
        |entry - level| |bias - target| / moves small large + |entry - level|) / eps := by
  rw [datum, datum, ← sub_div, abs_div, abs_of_pos positive,
    show curve cut - (entry - stop) - (curve cut - (level - finish)) = (stop - finish) - (entry - level) by ring]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add_left
    (arrival.stability second box long positive descend tiny near) _)) positive.le

theorem Arrival.initial_sensitivity
    (arrival : Arrival curve speed eps bias entry initial lo hi cut delay length path stop)
    (second : Arrival curve speed eps bias entry secondStart lo hi cut delay length other finish)
    (box : Box curve speed lo hi small large) (long : 0 < delay) (positive : 0 < eps)
    (descend : Descends curve speed lo hi small large delay eps) (tiny : |bias| ≤ small) :
    |datum curve eps entry cut stop - datum curve eps entry cut finish| ≤
      (large / (small * moves small large * eps)) * Real.exp (-(decay small large / eps * delay)) *
        |initial - secondStart| := by
  apply (arrival.datum_stability second box long positive descend tiny tiny).trans_eq
  simp only [response, sub_self, abs_zero, zero_mul, zero_div, add_zero]
  ring

variable {Index : Type*} [TopologicalSpace Index] {domain : Set Index}
  {biases entries starts stops : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem stops_continuous (box : Box curve speed lo hi small large) (long : 0 < delay) (positive : 0 < eps)
    (descend : Descends curve speed lo hi small large delay eps)
    (tiny : ∀ idx ∈ domain, |biases idx| ≤ small)
    (arrivals : ∀ idx ∈ domain, Arrival curve speed eps (biases idx) (entries idx) (starts idx)
      lo hi cut delay length (paths idx) (stops idx)) (biasCont : ContinuousOn biases domain)
    (entryCont : ContinuousOn entries domain) (startCont : ContinuousOn starts domain) : ContinuousOn stops domain := by
  intro idx mem
  let errors := fun other => (starts other - starts idx, entries other - entries idx, biases other - biases idx)
  have cont : ContinuousWithinAt errors domain idx :=
    ((startCont idx mem).sub continuousWithinAt_const).prodMk
      (((entryCont idx mem).sub continuousWithinAt_const).prodMk ((biasCont idx mem).sub continuousWithinAt_const))
  have limit := (((variation_continuous small large (curve hi - curve lo) eps delay).tendsto _).comp
    cont.tendsto).div_const (moves small large)
  have zero : response small large (curve hi - curve lo) eps delay |(errors idx).1|
      |(errors idx).2.1| |(errors idx).2.2| / moves small large = 0 := by simp [errors, response]
  rw [zero] at limit
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ limit
  filter_upwards [self_mem_nhdsWithin] with next inside
  rw [Real.dist_eq]
  exact (arrivals next inside).stability (arrivals idx mem) box long positive descend (tiny _ inside) (tiny _ mem)

theorem Box.transfer (box : Box curve speed lo hi small large) (window : Window curve lo hi cut level delay length radius) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ (domain : Set Index) (biases entries starts : Index → ℝ),
      ContinuousOn biases domain → ContinuousOn entries domain → ContinuousOn starts domain →
      (∀ idx ∈ domain, |biases idx| ≤ small) → (∀ idx ∈ domain, |entries idx - level| ≤ radius) →
      MapsTo starts domain (Ioc cut hi) → ∃ (paths : Index → ℝ → ℝ) (stops : Index → ℝ),
        ContinuousOn stops domain ∧ ContinuousOn (fun idx => datum curve eps (entries idx) cut (stops idx)) domain ∧
        ∀ idx ∈ domain, Arrival curve speed eps (biases idx) (entries idx) (starts idx)
          lo hi cut delay length (paths idx) (stops idx) ∧
          |datum curve eps (entries idx) cut (stops idx) - refSlope curve speed (biases idx) cut| ≤
            errorSize small large * eps := by
  filter_upwards [self_mem_nhdsWithin, box.arrive window, box.negative_velocity window.long,
    box.arrival_estimate window.long] with eps positive existsPath descend estimate
  intro domain biases entries starts biasCont entryCont startCont tiny near valid
  choose! paths stops arrived using fun idx mem => existsPath _ (tiny idx mem) _ (near idx mem) _ (valid mem)
  have cont := stops_continuous box window.long positive descend tiny arrived biasCont entryCont startCont
  refine ⟨paths, stops, cont, ?_, fun idx mem =>
    ⟨arrived idx mem, estimate _ (tiny idx mem) _ _ _ _ _ _ (arrived idx mem)⟩⟩
  unfold datum
  fun_prop

end LongestPeriod.Branch
