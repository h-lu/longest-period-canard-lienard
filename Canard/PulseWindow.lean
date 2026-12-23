module

public import Canard.Exhaustion

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Passage

def leftWidth (base cap : ℝ) := (cap - base) * √base

def pulseWindow (base cap : ℝ) := Icc (-(leftWidth base cap)) (depthPower base)

variable {Index : Type*} {along : Filter Index} {fast slow path : ℝ → ℝ}
  {fold height lower upper delta bias cap base eta clock small large : ℝ}
  {deltas biases caps bases : Index → ℝ} {paths : Index → ℝ → ℝ}

theorem pulse_maps (pos : 0 < base) : MapsTo (localLevel base) (pulseWindow base cap) (Icc (-cap) 0) := by
  intro point mem
  have root := Real.sqrt_pos_of_pos pos
  have left : base - cap ≤ point / √base := (le_div_iff₀ root).mpr (by
    have before := mem.1; unfold leftWidth at before; linarith)
  have right : point / √base ≤ base := (div_le_iff₀ root).mpr mem.2
  unfold localLevel
  exact ⟨by linarith, by linarith⟩

theorem pulse_point (pos : 0 < base) (clock : ℝ) :
    √base * |-localLevel base clock - base| = |clock| := by
  have root := Real.sqrt_pos_of_pos pos
  rw [show -localLevel base clock - base = -(clock / √base) by unfold localLevel; ring,
    abs_neg, abs_div, abs_of_pos root, mul_div_cancel₀ _ root.ne']

theorem pulse_envelope (bounds : VariationBounds fast slow fold delta bias cap base small large path)
    (pos : 0 < base) (low : 0 < small) (mem : clock ∈ pulseWindow base cap) :
    |localPulse fast slow fold delta bias cap base clock| ≤ 2 * Real.exp (4 * small) * Real.exp (-(small / 2 * |clock|)) := by
  have valid := depth_mem_of_level (pulse_maps pos mem)
  obtain ⟨good, upper⟩ := bounds.peak _ valid
  rw [neg_neg] at good upper
  rw [localPulse, abs_of_pos (div_pos good pos), div_le_iff₀ pos]
  have dist := depthPower_distance pos.le valid.1
  rw [pulse_point pos] at dist
  have comp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left dist (half_pos low).le))
  apply upper.trans
  apply (mul_le_mul_of_nonneg_left comp (by positivity : 0 ≤ 2 * base * Real.exp (4 * small))).trans_eq
  ring

theorem Escape.left_growth (escape : Escape along deltas biases caps bases) :
    Tendsto (fun idx => leftWidth (bases idx) (caps idx)) along atTop := by
  have left : Tendsto (fun idx => caps idx - bases idx) along atTop := tendsto_atTop_mono'
    _ (escape.room.mono fun _ room => by linarith) escape.recedes
  exact left.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp escape.recedes)

theorem Escape.right_growth (escape : Escape along deltas biases caps bases) :
    Tendsto (fun idx => depthPower (bases idx)) along atTop :=
  escape.recedes.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp escape.recedes)

theorem Escape.interior (escape : Escape along deltas biases caps bases) :
    ∀ᶠ idx in along, bases idx ∈ Ioo 0 (caps idx) := by
  filter_upwards [escape.room, escape.recedes.eventually_gt_atTop 0] with idx room pos
  exact ⟨pos, by linarith⟩

theorem Crossing.sensitivity_continuous (arc : Crossing fast slow fold delta bias cap base path)
    (box : FoldBox fast slow fold delta bias cap) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (valid : base ∈ Ioo 0 cap) :
    ContinuousOn (sensitivity fast slow fold delta bias cap base) (Icc (-cap) 0) := by
  let rate := linearRate fast slow fold delta bias path
  have cont : ContinuousOn rate (Icc (-cap) 0) := by
    apply (((arc.response_continuous box shape control).add (arc.change_continuous box shape control)).comp
      continuous_neg.continuousOn (fun _ mem => depth_mem_of_level mem)).congr
    intro point mem
    have eq := linearRate_eq shape control (arc.drift_pos box (depth_mem_of_level mem))
    rw [neg_neg] at eq
    exact eq
  have order := neg_nonpos.mpr box.nonneg
  have prim := intervalIntegral.continuousOn_primitive_interval'
    (cont.intervalIntegrable_of_Icc (μ := volume) order)
    (show -base ∈ uIcc (-cap) 0 by rw [uIcc_of_le order]; exact ⟨neg_le_neg valid.2.le, neg_nonpos.mpr valid.1.le⟩)
  rw [uIcc_of_le order] at prim
  apply (continuousOn_const (c := base / driftAt slow fold delta bias path base) |>.mul
    (Real.continuous_exp.comp_continuousOn prim)).congr
  intro point mem
  have eq := (arc.shot_diff box shape control valid (depth_mem_of_level mem)).deriv
  rw [neg_neg] at eq
  rw [sensitivity, eq, neg_neg]
  rfl

theorem Entrance.local_regular (entrance : Entrance along fast slow fold height eta deltas biases caps bases paths)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∀ᶠ idx in along, ContinuousOn (localPulse fast slow fold (deltas idx) (biases idx) (caps idx) (bases idx))
      (pulseWindow (bases idx) (caps idx)) := by
  filter_upwards [entrance.solutions, entrance.boxes, entrance.escape.interior] with idx arc box valid
  exact ((arc.sensitivity_continuous box shape control valid).comp
    (show ContinuousOn (localLevel (bases idx)) _ by unfold localLevel; fun_prop) (pulse_maps valid.1)).div_const _

end LongestPeriod.Passage
