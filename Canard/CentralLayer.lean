module

public import Canard.CentralPhysical

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Central

def layer (decay eps cap pos : ℝ) := Real.exp (-(decay / eps * (cap - |pos|)))

def layerSize (cap low high scale : ℝ) := amplitude cap low scale * high

def layerRate (cap low high : ℝ) := drift low high * cap

variable {fast slow path approx : ℝ → ℝ} {cap low high room scale eps bias target side pos decay error : ℝ}

theorem Band.layer_pos (band : Band slow cap low high) : 0 < layerRate cap low high :=
  mul_pos band.drift_pos band.length

theorem Band.layer_size_pos (band : Band slow cap low high) (scale : ℝ) : 0 < layerSize cap low high scale :=
  mul_pos (Real.exp_pos _) (band.positive.trans_le band.ordered)

theorem layer_integral (positive : 0 < eps) (rate : 0 < decay) (length : 0 < cap) :
    (∫ pos in (-cap)..cap, layer decay eps cap pos) ≤ 2 * (eps / decay) := by
  have cont : Continuous (layer decay eps cap) := by unfold layer; fun_prop
  have change := intervalIntegral.integral_comp_sub_left (a := 0) (b := cap)
    (fun pos => Real.exp (-(decay / eps * (pos - 0)))) cap
  simp only [sub_self, sub_zero] at change
  have bound := Inward.exponential_integral (div_pos rate positive) 0 cap
  simp only [sub_zero, inv_div] at bound
  have half : (∫ pos in (0 : ℝ)..cap, layer decay eps cap pos) ≤ eps / decay := by
    refine le_trans (le_of_eq ?_) (change.trans_le bound)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le length.le]
    exact fun _ mem => by rw [layer, abs_of_nonneg mem.1]
  have reflect := intervalIntegral.integral_comp_neg (a := 0) (b := cap) (layer decay eps cap)
  simp only [layer, abs_neg, neg_zero] at reflect
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (-cap) 0)
    (cont.intervalIntegrable 0 cap), two_mul]
  exact add_le_add (reflect.symm.trans_le half) half

theorem Graph.layer_bound (graph : Graph fast slow eps bias side 0 cap low high path)
    (test : Approximation fast slow eps target cap low high (error * eps ^ 2) approx)
    (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (tiny : eps ≤ 1) (mem : pos ∈ Icc 0 cap) {size : ℝ} (offset : |bias - target| ≤ size * eps ^ 2) :
    |path pos - approx (side * pos)| ≤ layerSize cap low high scale * layer (layerRate cap low high) eps cap pos +
      massCeiling cap low high scale * ((size + error) / low) * eps := by
  let trial := test.trial unit band.positive positive
  have limit := (graph.restrict mem.1).gaussian (trial.restrict mem.1) band unit positive small mem.1 mem.2 le_rfl
    (error := (size + error) * eps) (by
      intro time inside
      apply (abs_add_le _ _).trans
      apply (add_le_add offset (test.accuracy _ (wing_mem unit (Icc_subset_Icc_left mem.1 inside)))).trans_eq
      ring)
  apply limit.trans
  apply add_le_add
  · have terminal := right_mem_Icc.mpr band.length.le
    have close := band_difference band.positive (graph.bounded terminal) (trial.bounded terminal)
    have decay := band.drift_pos
    have expBound : Real.exp (-(drift low high / eps * (cap ^ 2 - pos ^ 2))) ≤
        layer (layerRate cap low high) eps cap pos := by
      rw [layer, layerRate, abs_of_nonneg mem.1, Real.exp_le_exp, neg_le_neg_iff]
      have order : cap * (cap - pos) ≤ cap ^ 2 - pos ^ 2 := by
        nlinarith [mul_nonneg mem.1 (sub_nonneg.mpr mem.2)]
      apply le_trans _ (mul_le_mul_of_nonneg_left order (div_pos decay positive).le)
      exact le_of_eq (by ring)
    rw [layerSize, amplitude, mul_right_comm _ high]
    exact mul_le_mul (mul_le_mul_of_nonneg_left expBound (Real.exp_pos _).le) close
      (abs_nonneg _) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  · have one : eps / (pos + √eps) ≤ 1 := by
      apply le_trans _ (Real.sqrt_le_one.mpr tiny)
      apply le_trans _ Real.div_sqrt.le
      exact div_le_div_of_nonneg_left positive.le (Real.sqrt_pos.mpr positive) (le_add_of_nonneg_left mem.1)
    have errorPos := (abs_nonneg _).trans (test.accuracy _ (wing_mem unit mem))
    have nonneg := add_nonneg (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans offset) (pow_pos positive 2))
      (nonneg_of_mul_nonneg_left errorPos (pow_pos positive 2))
    have upper := mul_le_of_le_one_right (band.ceiling_pos scale).le one
    apply (mul_le_mul_of_nonneg_right upper (div_nonneg (mul_nonneg nonneg positive.le) band.positive.le)).trans_eq
    ring

theorem Segment.layer_bound (segment : Segment fast slow eps bias cap low high path)
    (test : Approximation fast slow eps target cap low high (error * eps ^ 2) approx)
    (band : Band slow cap low high) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (tiny : eps ≤ 1) (inside : pos ∈ Icc (-cap) cap) {size : ℝ} (offset : |bias - target| ≤ size * eps ^ 2) :
    |path pos - approx pos| ≤ layerSize cap low high scale * layer (layerRate cap low high) eps cap pos +
      massCeiling cap low high scale * ((size + error) / low) * eps := by
  rcases le_total pos 0 with before | after
  · have unit : |(-1 : ℝ)| = 1 := by norm_num
    simpa only [wing, neg_one_mul, neg_neg, layer, abs_neg] using
      (segment.wing_graph unit).layer_bound test band unit positive small tiny
        (show -pos ∈ Icc 0 cap from ⟨neg_nonneg.mpr before, neg_le.mp inside.1⟩) offset
  · simpa only [wing, one_mul] using (segment.wing_graph abs_one).layer_bound test band abs_one positive small
      tiny (show pos ∈ Icc 0 cap from ⟨after, inside.2⟩) offset

theorem Corridor.layer_bound (corridor : Corridor fast slow cap low high room)
    {terms : ℕ → ℝ → ℝ} (series : Series fast slow cap terms) (scale : ℝ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ bias, |bias| ≤ scale * eps →
      ∀ path, Segment fast slow eps bias cap low high path → ∀ pos ∈ Icc (-cap) cap,
      |path pos - principal fast slow pos| ≤
        layerSize cap low high scale * layer (layerRate cap low high) eps cap pos + bound * eps := by
  obtain ⟨size, sizePos, biasEstimate⟩ := series.matched_bias corridor scale 1
  obtain ⟨error, errorPos, test⟩ := series.approximation corridor 1
  obtain ⟨head, headPos, headEstimate⟩ := uniform_bound (series.correction_continuous 1) cap
  have ceiling := corridor.toBand.ceiling_pos scale
  have pos := corridor.positive
  refine ⟨massCeiling cap low high scale * ((size + error) / low) + head, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    biasEstimate, test] with eps member short good approx
  have positive : 0 < eps := member
  have tiny : eps ≤ 1 := le_of_lt short
  intro bias small path segment coord inside
  have matched : MatchedAt fast slow eps bias cap low high (path (-cap)) (path cap) :=
    (matched_iff corridor.length).mpr ⟨path, segment, rfl, rfl⟩
  have tracking := segment.layer_bound approx corridor.toBand positive small tiny inside
    (good _ small matched.matches)
  apply (abs_sub_le _ (partialSlope terms 1 eps coord) _).trans
  rw [add_mul _ head, ← add_assoc, series.correction_eq _ _ inside, abs_mul, abs_of_pos positive, mul_comm eps]
  exact add_le_add tracking (mul_le_mul_of_nonneg_right (headEstimate _ ⟨positive.le, tiny⟩ _ inside) positive.le)

end LongestPeriod.Central
