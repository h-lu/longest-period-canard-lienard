module

public import Canard.ExitRate

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LongestPeriod.Passage

variable {fast slow weight : ℝ → ℝ} {fold height lower upper radius delta bias limit level coord target : ℝ}

theorem rate_envelope {size cost error drift : ℝ} (pos : 0 < delta) (safe : 1 / 2 ≤ drift)
    (nonneg : 0 ≤ size) (good : 0 ≤ cost) (bound : |error| ≤ size * delta + cost * (delta * coord) ^ 2) :
    |error / drift| ≤ 2 * (size + cost) * delta * (1 + delta * coord ^ 2) := by
  have positive := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) safe
  rw [abs_div, abs_of_pos positive, div_le_iff₀ positive]
  refine bound.trans (le_trans ?_ (mul_le_mul_of_nonneg_left safe (by positivity)))
  linarith only [mul_nonneg good pos.le, mul_nonneg nonneg (sq_nonneg (delta * coord))]

theorem ExitPoint.shift_bound (point : ExitPoint slow fold radius delta bias limit level coord) (factor : ℝ) :
    |factor * delta * (level / coord)| ≤ |factor| * limit * delta := by
  rw [abs_mul, abs_mul factor, abs_of_pos point.pos, mul_right_comm |factor| limit]
  exact mul_le_mul_of_nonneg_left point.elapsed_div (mul_nonneg (abs_nonneg _) point.pos.le)

theorem height_envelope (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (pos : 0 ≤ radius) (nonneg : 0 ≤ limit) :
    ∃ charge ≥ 0, ∀ ⦃delta bias level coord target⦄, ExitPoint slow fold radius delta bias limit level coord →
      target ∈ Icc 0 limit →
      |heightRate fast slow fold delta bias level coord target +
        tailDamping slow fold delta bias coord target * heightOffset fast slow fold delta level coord target| ≤
      charge * delta * (1 + delta * coord ^ 2) := by
  obtain ⟨cost, costPos, quad⟩ := height_defect_cost shape control units pos
  have reg : ContDiff ℝ ∞ (fun offset => 1 - 2 * phi fast fold offset) := by have := shape.phi_smooth; fun_prop
  obtain ⟨bound, boundPos, linear⟩ := chord_cost reg pos
  let factor := foldCorrection fast slow fold
  let size := 1 + |factor| * limit + 2 * (bound * limit + |factor|)
  have high : 0 ≤ size := by unfold size; positivity
  refine ⟨2 * (size + cost), by positivity, ?_⟩
  intro delta bias level coord target point valid
  have price := linear _ point.inside
  rw [shape.phi_zero units, show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, sub_zero] at price
  rw [point.height_identity fast valid.1]
  apply rate_envelope point.pos point.drift high costPos
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) (point.height_tail (factor := factor) boundPos valid price)).trans
  apply (add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add point.small (quad _ point.inside)))
    (point.shift_bound factor)) (le_refl _)).trans_eq
  unfold size
  ring

theorem time_envelope (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (reg : ContDiff ℝ ∞ weight) (pos : 0 ≤ radius) (nonneg : 0 ≤ limit) :
    ∃ charge ≥ 0, ∀ ⦃delta bias level coord⦄, ExitPoint slow fold radius delta bias limit level coord →
      |timeRate fast slow weight fold delta bias level coord| ≤ charge * delta * (1 + delta * coord ^ 2) := by
  obtain ⟨cost, costPos, quad⟩ := weight_defect_cost shape control units reg pos
  let factor := 2 * deriv (weighted slow weight 0) fold
  let size := |weight fold| + |factor| * limit
  have high : 0 ≤ size := by unfold size; positivity
  refine ⟨2 * (size + cost), by positivity, ?_⟩
  intro delta bias level coord point
  rw [point.time_identity]
  apply rate_envelope point.pos point.drift high costPos
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) (point.shift_bound factor)).trans
  rw [abs_mul (weight fold)]
  exact (add_le_add (add_le_add (quad _ point.inside) (mul_le_mul_of_nonneg_left point.small (abs_nonneg _)))
    (le_refl _)).trans_eq (by unfold size; ring)

theorem head_envelope (control : H2 slow fold lower upper) (units : Normalized fast slow fold)
    (reg : ContDiff ℝ ∞ weight) (pos : 0 ≤ radius) {size : ℝ} (nonneg : 0 ≤ size) :
    ∃ charge ≥ 0, ∀ ⦃delta bias coord⦄, 0 < delta → |bias| ≤ delta → |coord| ≤ size → |delta * coord| ≤ radius →
      1 / 2 ≤ speed slow fold (inner delta bias) coord →
      |weighted slow weight bias (fold + delta * coord) - weight fold| ≤ charge * delta := by
  obtain ⟨cost, costPos, linear⟩ := chord_cost (rise_smooth control reg) pos
  let charge := 2 * (cost * size + |weight fold|)
  have good : 0 ≤ charge := by unfold charge; positivity
  refine ⟨charge, good, ?_⟩
  intro delta bias coord width thin short small safe
  have positive : 0 < bias - slow (fold + delta * coord) := (by norm_num : (0 : ℝ) < 1/2).trans_le safe
  have estimate := linear _ small
  rw [rise_zero units, sub_zero, abs_mul, abs_of_pos width] at estimate
  have eq : weighted slow weight bias (fold + delta * coord) - weight fold =
      (weightRise slow weight fold (delta * coord) - weight fold * bias) / (bias - slow (fold + delta * coord)) := by
    unfold weighted density weightRise
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos positive, div_le_iff₀ positive]
  apply le_trans _ (mul_le_mul_of_nonneg_left safe (mul_nonneg good width.le))
  apply (abs_sub _ _).trans
  rw [abs_mul (weight fold)]
  exact (add_le_add (estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left short width.le) costPos))
    (mul_le_mul_of_nonneg_left thin (abs_nonneg _))).trans_eq (by unfold charge; ring)

end LongestPeriod.Passage
