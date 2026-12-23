module

public import Canard.ExitChart

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

def limitingPair (basis : Airy.Basis) (initial : ℝ) : Plane := (basis.exitMap initial, basis.exitMap initial)

def departureValue (fast slow : ℝ → ℝ) (fold radius delta : ℝ) (params : Plane) : Plane :=
  Classical.epsilon fun value => ∃ stop path,
    Departure fast slow fold delta params.2 (radius / delta) params.1 stop path ∧
    value = exitPair slow fold delta params.2 stop path

structure ExitZone (fast slow : ℝ → ℝ) (fold radius : ℝ) : Prop where
  positive : 0 < radius
  boxes : ∀ delta bias, 0 < delta → |bias| ≤ 1/4 → ExitBox fast slow fold delta bias (radius / delta)

variable {fast slow path : ℝ → ℝ} {fold height lower upper radius initial delta bias stop : ℝ}
  {signal : ℝ → ExitBase} {readout : ExitBase × Plane → Plane}

theorem exit_zones (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) :
    ∃ size > 0, ∀ radius ∈ Ioc 0 size, ExitZone fast slow fold radius := by
  obtain ⟨size, pos, boxes⟩ := exit_boxes shape control units
  exact ⟨size, pos, fun radius mem => ⟨mem.1, fun delta _ width tiny =>
    boxes _ _ _ width ((mul_div_cancel₀ radius width.ne').trans_le mem.2) tiny⟩⟩

theorem ExitBox.zero_scale (box : ExitBox fast slow fold 1 0 radius) (width : 0 < delta) :
    ExitBox fast slow fold delta 0 (radius / delta) := by
  have inside (coord : ℝ) (mem : |coord| ≤ radius / delta) : |delta * coord| ≤ radius := by
    rw [abs_mul, abs_of_pos width]
    exact (le_div_iff₀' width).mp mem
  exact ⟨fun coord mem => by simpa only [one_mul] using box.curve _ (inside coord mem),
    fun coord mem => by simpa only [speed, inner, one_mul] using box.drift _ (inside coord mem)⟩

theorem ExitZone.zero_box (zone : ExitZone fast slow fold radius) : ExitBox fast slow fold 1 0 radius := by
  simpa only [div_one] using zone.boxes 1 0 zero_lt_one (by norm_num)

theorem ExitBox.phi_pos (box : ExitBox fast slow fold 1 0 radius) :
    ∀ shift ∈ Icc 0 radius, 0 < phi fast fold shift :=
  Tail.positive_phi zero_lt_one (by rw [div_one]; exact box)

theorem Departure.value (departure : Departure fast slow fold delta bias (radius / delta) initial stop path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (box : ExitBox fast slow fold delta bias (radius / delta)) :
    departureValue fast slow fold radius delta (initial, bias) = exitPair slow fold delta bias stop path := by
  have witness : ∃ value : Plane, ∃ finish other,
      Departure fast slow fold delta bias (radius / delta) initial finish other ∧
      value = exitPair slow fold delta bias finish other := ⟨_, _, _, departure, rfl⟩
  obtain ⟨finish, other, solution, eq⟩ := Classical.epsilon_spec witness
  obtain ⟨times, agree⟩ := departure.unique solution shape control box
  subst finish
  refine eq.trans (Prod.ext rfl ?_)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le departure.pos.le]
  intro time mem
  simp only [agree mem]

theorem boundary_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (basis : Airy.Basis) (positive : 0 < radius)
    (box : ExitBox fast slow fold 1 0 radius) (initial : ℝ) :
    Tendsto (fun delta => departureValue fast slow fold radius delta (initial, 0)) (𝓝[>] 0)
      (𝓝 (limitingPair basis initial)) := by
  have widths : ∀ᶠ delta : ℝ in 𝓝[>] 0, 0 < delta := eventually_mem_nhdsWithin
  have far : Tendsto (fun delta => radius / delta) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0) from tendsto_id).inv_tendsto_nhdsGT_zero.const_mul_atTop positive
  have boxes := widths.mono fun _ width => box.zero_scale width
  have available : ∀ᶠ delta : ℝ in 𝓝[>] 0, ∃ path : ℝ → ℝ, ∃ stop,
      Departure fast slow fold delta 0 (radius / delta) initial stop path := by
    filter_upwards [boxes, far.eventually_gt_atTop |initial|] with delta valid high
    exact departure_exists shape control valid high
  obtain ⟨paths, chosen⟩ := eventually_select available
  obtain ⟨stops, solutions⟩ := eventually_select chosen
  have family : ExitFamily (𝓝[>] 0) fast slow fold id (fun _ => 0) (fun delta => radius / delta)
      (fun _ => initial) stops paths :=
    ⟨widths, tendsto_id.mono_right nhdsWithin_le_nhds, tendsto_const_nhds, far, boxes, solutions⟩
  have start : Tendsto (fun _ : ℝ => initial) (𝓝[>] 0) (𝓝 (basis.trajectory initial 0)) := by
    rw [basis.trajectory_initial]; exact tendsto_const_nhds
  have model := trajectory_pole basis initial
  refine ((family.stop_limit shape control units model start).prodMk_nhds
    (family.elapsed_limit shape control units model start)).congr' ?_
  filter_upwards [solutions, boxes] with delta departure valid
  exact (departure.value shape control valid).symm

theorem ExitChart.boundary (chart : ExitChart fast slow fold radius initial signal readout)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (basis : Airy.Basis) (positive : 0 < radius) (box : ExitBox fast slow fold 1 0 radius) :
    (fun coord => readout (signal 0, coord, 0)) =ᶠ[𝓝 initial] limitingPair basis := by
  have near := (contDiffAt_infty.mp chart.smooth 1).eventually (by simp)
  have map (arg : ExitBase) : Continuous fun coord : ℝ => (arg, coord, (0 : ℝ)) := by fun_prop
  have localEq := eventually_eventually_nhds.mpr chart.represents
  have inject : Continuous fun coord : ℝ => ((0, coord, 0) : ExitInput) := by fun_prop
  filter_upwards [((map (signal 0)).tendsto initial).eventually near,
    (inject.tendsto initial).eventually localEq] with coord reg valid
  have joins : Tendsto (fun delta => (signal delta, coord, (0 : ℝ))) (𝓝[>] 0) (𝓝 (signal 0, coord, (0 : ℝ))) :=
    ((chart.continuous.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have exactNear : Tendsto (fun delta : ℝ => ((delta, coord, 0) : ExitInput)) (𝓝[>] 0) (𝓝 (0, coord, 0)) :=
    (continuous_id.prodMk continuous_const |>.tendsto 0).mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique (reg.continuousAt.tendsto.comp joins)
  refine (boundary_limit shape control units basis positive box coord).congr' ?_
  have large : Tendsto (fun delta => radius / delta) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0) from tendsto_id).inv_tendsto_nhdsGT_zero.const_mul_atTop positive
  filter_upwards [exactNear.eventually valid, eventually_mem_nhdsWithin, large.eventually_gt_atTop |coord|]
    with delta rep width high
  have active := box.zero_scale width
  obtain ⟨path, stop, departure⟩ := departure_exists shape control active high
  exact (departure.value shape control active).trans (rep width active stop path departure).symm

theorem ExitChart.local_value (chart : ExitChart fast slow fold radius initial signal readout)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (zone : ExitZone fast slow fold radius) :
    ∀ᶠ data in 𝓝 ((0, initial, 0) : ExitInput), 0 < data.1 →
      departureValue fast slow fold radius data.1 =ᶠ[𝓝 data.2] fun params => readout (signal data.1, params) := by
  have condition : ∀ᶠ data in 𝓝 ((0, initial, 0) : ExitInput),
      |data.2.2| < 1/4 ∧ data.1 * |data.2.1| < radius := by
    refine (continuous_snd.snd.abs.continuousAt.eventually_lt_const (by norm_num)).and
      ((continuous_fst.mul continuous_snd.fst.abs).continuousAt.eventually_lt_const ?_)
    simpa using zone.positive
  filter_upwards [eventually_eventually_nhds.mpr (chart.represents.and condition)] with data near positive
  have inject : Tendsto (fun params => (data.1, params)) (𝓝 data.2) (𝓝 data) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [inject.eventually near] with params valid
  have box := zone.boxes _ _ positive valid.2.1.le
  obtain ⟨path, stop, departure⟩ := departure_exists shape control box ((lt_div_iff₀' positive).mpr valid.2.2)
  exact (departure.value shape control box).trans (valid.1 positive box stop path departure).symm

end LongestPeriod.Passage
