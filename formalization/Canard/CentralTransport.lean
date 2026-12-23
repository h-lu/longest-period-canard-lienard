module

public import Canard.CentralTracking

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Central

variable {fast slow actual approx : ℝ → ℝ} {fold height lower upper cap low high room scale eps bias side error edge : ℝ}

theorem Corridor.inward (corridor : Corridor fast slow cap low high room)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (test : Approximation fast slow eps 0 cap low high (error * eps) (principal fast slow))
    (unit : |side| = 1) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (safe : |edge - principal fast slow (side * cap)| < room)
    (close : comparisonBound eps cap low high scale (scale + error)
      |edge - principal fast slow (side * cap)| < room) :
    ∃ path, Graph fast slow eps bias side 0 cap low high path ∧ path cap = edge ∧
      MapsTo path (Icc 0 cap) (Ioo low high) := by
  have regular := outward_regular shape control corridor.positive eps bias side cap high
  obtain ⟨path, final, cont, eq⟩ := regular.backward_solution corridor.length.le corridor.ordered edge
  have graph {start : ℝ} (left : 0 ≤ start) (bounds : MapsTo path (Icc start cap) (Icc low high)) :
      Graph fast slow eps bias side start cap low high path :=
    ⟨bounds, fun _ mem => eq _ (Icc_subset_Icc_left left mem) (bounds mem)⟩
  have last : path cap ∈ Ioo low high := final.symm ▸ corridor.contains
    (wing_mem unit (right_mem_Icc.mpr corridor.length.le)) safe
  have interior : MapsTo path (Icc 0 cap) (Ioo low high) := by
    refine backward_interior cont last ?_
    intro first mem bounds
    have result := (graph mem.1 bounds).track test corridor.toBand unit positive small mem
      (by rwa [sub_zero] : |bias - 0| ≤ scale * eps)
    rw [final] at result
    exact corridor.contains (wing_mem unit mem) (result.trans_lt close)
  exact ⟨path, graph le_rfl (interior.mono_right Ioo_subset_Icc_self), final, interior⟩

theorem comparison_limit (cap low high scale error edge : ℝ) :
    Tendsto (fun eps => comparisonBound eps cap low high scale error edge) (𝓝[>] 0)
      (𝓝 (amplitude cap low scale * edge)) := by
  have continuous : Continuous (fun eps => comparisonBound eps cap low high scale error edge) := by
    unfold comparisonBound
    fun_prop
  simpa [comparisonBound] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (continuous.tendsto 0)

def Solvable (fast slow : ℝ → ℝ) (cap low high scale radius eps : ℝ) :=
  ∀ side : ℝ, |side| = 1 → ∀ bias, |bias| ≤ scale * eps → ∀ edge,
    |edge - principal fast slow (side * cap)| < radius →
    ∃ path, Graph fast slow eps bias side 0 cap low high path ∧ path cap = edge ∧
      MapsTo path (Icc 0 cap) (Ioo low high)

theorem Corridor.transport (corridor : Corridor fast slow cap low high room)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (inside : fold < -cap) (scale : ℝ) : ∃ radius : ℝ, 0 < radius ∧
    ∀ᶠ eps : ℝ in 𝓝[>] 0, Solvable fast slow cap low high scale radius eps := by
  obtain ⟨bound, _, test⟩ := corridor.principal_test shape control inside
  let radius := min room (room / 2 / amplitude cap low scale)
  have pos : 0 < amplitude cap low scale := Real.exp_pos _
  have margin := corridor.margin
  have good : amplitude cap low scale * radius < room := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) pos.le)
    rw [mul_div_cancel₀ _ pos.ne']
    linarith
  refine ⟨radius, lt_min margin (by positivity), ?_⟩
  filter_upwards [self_mem_nhdsWithin, (comparison_limit cap low high scale (scale + bound) radius).eventually
    (gt_mem_nhds good)] with eps positive close
  intro side unit bias small edge safe
  refine corridor.inward shape control (test eps positive) unit positive small
    (safe.trans_le (min_le_left _ _)) ?_
  exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left safe.le pos.le) _) close

theorem Graph.continuous_family {family : ℝ → ℝ → ℝ} {boundary : ℝ → ℝ} {window : Set ℝ}
    (band : Band slow cap low high) (unit : |side| = 1) (positive : 0 < eps)
    (small : ∀ bias ∈ window, |bias| ≤ scale * eps) (continuous : ContinuousOn boundary window)
    (graphs : ∀ bias ∈ window, Graph fast slow eps bias side 0 cap low high (family bias))
    (terminal : ∀ bias ∈ window, family bias cap = boundary bias) (time : ℝ) (mem : time ∈ Icc 0 cap) :
    ContinuousOn (fun bias => family bias time) window := by
  intro target inside
  have near : ContinuousWithinAt (fun bias => comparisonBound eps cap low high scale (|bias - target| / eps)
      |boundary bias - boundary target|) window target := by
    have cont := continuous target inside
    unfold comparisonBound
    fun_prop
  apply tendsto_iff_dist_tendsto_zero.mpr
  have go := near.tendsto
  simp only [sub_self, abs_zero, zero_div, comparisonBound, mul_zero, add_zero] at go
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ go
  filter_upwards [self_mem_nhdsWithin] with bias member
  have result := (graphs _ member).difference (graphs _ inside) band unit positive (small bias member) mem
  rw [terminal _ member, terminal _ inside] at result
  rw [Real.dist_eq]
  exact result

def window (scale eps : ℝ) := Icc (-(scale * eps)) (scale * eps)

structure EndData (fast slow : ℝ → ℝ) (cap scale radius eps side : ℝ) (boundary : ℝ → ℝ) : Prop where
  continuous : ContinuousOn boundary (window scale eps)
  close : ∀ bias ∈ window scale eps, |boundary bias - principal fast slow (side * cap)| < radius

structure Family (fast slow : ℝ → ℝ) (cap low high scale eps side : ℝ)
    (boundary : ℝ → ℝ) (family : ℝ → ℝ → ℝ) : Prop where
  graphs : ∀ bias ∈ window scale eps, Graph fast slow eps bias side 0 cap low high (family bias)
  terminal : ∀ bias ∈ window scale eps, family bias cap = boundary bias
  interior : ∀ bias ∈ window scale eps, MapsTo (family bias) (Icc 0 cap) (Ioo low high)
  continuous : ∀ time ∈ Icc 0 cap, ContinuousOn (fun bias => family bias time) (window scale eps)

theorem Solvable.family {radius : ℝ} {boundary : ℝ → ℝ}
    (existsGraph : Solvable fast slow cap low high scale radius eps) (band : Band slow cap low high)
    (positive : 0 < eps) (unit : |side| = 1) (data : EndData fast slow cap scale radius eps side boundary) :
    ∃ family, Family fast slow cap low high scale eps side boundary family := by
  have small (bias : ℝ) (inside : bias ∈ window scale eps) : |bias| ≤ scale * eps := abs_le.mpr inside
  choose! family graphs terminal interior using fun bias inside =>
    existsGraph side unit bias (small bias inside) _ (data.close bias inside)
  exact ⟨family, graphs, terminal, interior,
    Graph.continuous_family band unit positive small data.continuous graphs terminal⟩

end LongestPeriod.Central
