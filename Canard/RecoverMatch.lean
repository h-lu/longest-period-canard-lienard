module

public import Canard.OrbitOverlap

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Central

variable {fast slow path first last elapsed : ℝ → ℝ} {arcs : ℝ → Set Plane}
  {fold height lower upper low high cap side eps bias duration scale radius : ℝ} {orbit : Set Plane}

theorem Graph.physical (graph : Graph fast slow eps bias side 0 cap low high path)
    (shape : H1 fast fold height) (band : Band slow cap low high) (pos : 0 < eps) :
    ∃ arc length, TraceSegment (fun state => (-side) • field fast slow eps bias state) arc
      (point fast eps 0 (path 0)) (point fast eps (side * cap) (path cap)) length := by
  have positive (time : ℝ) (here : time ∈ Icc 0 cap) := band.positive.trans_le (graph.bounded here).1
  have actual : ∀ time ∈ Icc 0 cap, HasDerivAt (fun arg => point fast eps (side * arg) (path arg))
      ((eps * path time)⁻¹ • (-side) • field fast slow eps bias (point fast eps (side * time) (path time))) time := by
    intro time here
    have good := positive time here
    have horizontal := (hasDerivAt_id' time).const_mul side
    have vertical := ((shape.diff (side * time)).hasDerivAt.comp time horizontal).fun_sub
      ((graph.equation _ here).const_mul eps)
    apply (horizontal.prodMk vertical).congr_deriv
    ext <;> simp only [point, field, outwardRate, vector, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring
  have segment := time_change (rhs := fun state => -side • field fast slow eps bias state)
    (rate := fun time => (eps * path time)⁻¹) band.length
    ((continuousOn_const.mul graph.continuous).inv₀ (fun time here => (mul_pos pos (positive time here)).ne'))
    (fun time here => inv_pos.mpr (mul_pos pos (positive time here))) actual
  simp only [mul_zero] at segment
  exact ⟨_, _, segment⟩

theorem Graph.on_cycle (graph : Graph fast slow eps bias side 0 cap low high path)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (band : Band slow cap low high)
    (pos : 0 < eps) (unit : |side| = 1) (cycle : Cycle (field fast slow eps bias) orbit duration)
    (edge : point fast eps (side * cap) (path cap) ∈ orbit) : point fast eps 0 (path 0) ∈ orbit := by
  obtain ⟨arc, length, segment⟩ := graph.physical shape band pos
  have smooth := (smooth_field shape.smooth control.smooth eps bias).of_le (show (1 : WithTop ℕ∞) ≤ _ by simp)
  rcases (abs_eq zero_le_one).mp unit with rfl | rfl
  · simp only [neg_one_smul] at segment
    have backward := TraceSegment.reverse (rhs := field fast slow eps bias) segment
    exact backward.on_cycle cycle smooth backward.endpoints.1 edge backward.endpoints.2
  simp only [neg_neg, one_smul] at segment
  exact segment.on_cycle cycle smooth segment.endpoints.2 edge segment.endpoints.1

theorem recover_at {start finish travel : ℝ} {arc : Set Plane}
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (band : Band slow cap low high)
    (pos : 0 < eps) (solves : Solvable fast slow cap low high scale radius eps)
    (member : bias ∈ Icc lower upper) (small : bias ∈ window scale eps)
    (beginData : |start - principal fast slow (-1 * cap)| < radius)
    (endData : |finish - principal fast slow (1 * cap)| < radius)
    (outside : TraceSegment (field fast slow eps bias) arc (point fast eps (-cap) start)
      (point fast eps cap finish) travel) (avoid : avoidsLowerRay arc)
    (cycle : Cycle (field fast slow eps bias) orbit duration) (shared : (arc ∩ orbit).Nonempty) :
    ∃ center, Closed fast slow cap low high eps bias start finish arc travel center := by
  obtain ⟨common, here, there⟩ := shared
  have supported := outside.on_cycle cycle ((smooth_field shape.smooth control.smooth _ _).of_le (by simp)) here there
  obtain ⟨left, minus, leftEdge, _⟩ := solves (-1) (by norm_num) bias (abs_le.mpr small) _ beginData
  obtain ⟨right, plus, rightEdge, _⟩ := solves 1 abs_one bias (abs_le.mpr small) _ endData
  have firstHit := minus.on_cycle shape control band pos (by norm_num) cycle
    (by rw [neg_one_mul, leftEdge]; exact supported outside.endpoints.1)
  have lastHit := plus.on_cycle shape control band pos abs_one cycle
    (by rw [one_mul, rightEdge]; exact supported outside.endpoints.2)
  have eq : left 0 = right 0 := by
    obtain ⟨curve, peak, west, east, rfl, turns⟩ := Competitor.turns_exist shape control pos member
      (control.equilibrium_at member) cycle
    have origin := left_mem_Icc.mpr band.length.le
    have low := sub_lt_self (fast 0) (mul_pos pos (band.positive.trans_le (minus.bounded origin).1))
    have high := sub_lt_self (fast 0) (mul_pos pos (band.positive.trans_le (plus.bounded origin).1))
    exact mul_left_cancel₀ pos.ne' (sub_right_inj.mp (turns.lower_unique low firstHit high lastHit))
  obtain ⟨center, segment, one, two⟩ := (matched_iff band.length).mp
    (show MatchedAt fast slow eps bias cap low high start finish from
      ⟨left, right, ⟨minus, plus⟩, eq, leftEdge, rightEdge⟩)
  refine ⟨center, segment, one, two, segment.cycle shape band pos ?_ avoid⟩
  rwa [one, two]

theorem ReturnFamily.recover (data : ReturnFamily fast slow cap scale radius eps first last arcs elapsed)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (band : Band slow cap low high)
    (pos : 0 < eps) (solves : Solvable fast slow cap low high scale radius eps)
    (member : bias ∈ Icc lower upper) (small : bias ∈ window scale eps)
    (cycle : Cycle (field fast slow eps bias) orbit duration) (shared : (arcs bias ∩ orbit).Nonempty) :
    ∃ center, Closed fast slow cap low high eps bias (first bias) (last bias) (arcs bias) (elapsed bias) center :=
  recover_at shape control band pos solves member small (data.beginData.close _ small) (data.endData.close _ small)
    (data.outside _ small) (data.avoid _ small) cycle shared

end LongestPeriod.Central
