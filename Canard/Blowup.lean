module

public import Canard.Geometry
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Blowup

abbrev Ray := ℝ × ℝ × ℝ
abbrev Space := ℝ × Ray

def dilate (factor : ℝ) (vec : Ray) : Ray :=
  (factor * vec.1, factor ^ 2 * vec.2.1, factor ^ 3 * vec.2.2)

def squared (vec : Ray) := vec.1 ^ 2 + vec.2.1 ^ 2 + vec.2.2 ^ 2

def gauge (vec : Ray) (factor : ℝ) :=
  vec.1 ^ 2 * factor ^ 2 + vec.2.1 ^ 2 * factor ^ 4 + vec.2.2 ^ 2 * factor ^ 6

def hemisphere : Set Ray := {vec | squared vec = 1 ∧ 0 ≤ vec.2.2}

def projection (lifted : Space) := dilate lifted.1 lifted.2

variable {vec : Ray} {factor : ℝ}

theorem dilate_mul (first second : ℝ) (vec : Ray) :
    dilate first (dilate second vec) = dilate (first * second) vec := by
  simp only [dilate, mul_pow, mul_assoc]

theorem dilate_one (vec : Ray) : dilate 1 vec = vec := by simp [dilate]

theorem dilate_zero (vec : Ray) : dilate 0 vec = 0 := by simp [dilate]

theorem dilate_ne (nonzero : factor ≠ 0) (regular : vec ≠ 0) : dilate factor vec ≠ 0 := by
  intro zero
  have eq := congrArg (dilate factor⁻¹) zero
  rw [dilate_mul, inv_mul_cancel₀ nonzero, dilate_one] at eq
  exact regular (eq.trans (by simp [dilate]))

theorem gauge_eq (vec : Ray) (factor : ℝ) : gauge vec factor = squared (dilate factor vec) := by
  unfold gauge squared dilate
  simp only
  ring

theorem components (regular : vec ≠ 0) : vec.1 ≠ 0 ∨ vec.2.1 ≠ 0 ∨ vec.2.2 ≠ 0 := by
  by_contra! contrary
  exact regular (Prod.ext contrary.1 (Prod.ext contrary.2.1 contrary.2.2))

theorem squared_pos (regular : vec ≠ 0) : 0 < squared vec := by
  unfold squared
  rcases components regular with nonzero | nonzero | nonzero <;> positivity

theorem gauge_mono (regular : vec ≠ 0) : StrictMonoOn (gauge vec) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici ..) (by unfold gauge; fun_prop) ?_
  intro point inside
  rw [interior_Ici] at inside
  have pos : 0 < point := inside
  have diff := hasDerivAt_id' point
  have formula : deriv (gauge vec) point = _ :=
    ((((diff.fun_pow 2).const_mul (vec.1 ^ 2)).add ((diff.fun_pow 4).const_mul (vec.2.1 ^ 2))).add
      ((diff.fun_pow 6).const_mul (vec.2.2 ^ 2))).deriv
  rw [formula]
  rcases components regular with nonzero | nonzero | nonzero <;> positivity

theorem gauge_infty (regular : vec ≠ 0) : Tendsto (gauge vec) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop (squared_pos regular))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with arg large
  simp only [squared, gauge, add_mul, id_eq]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (le_self_pow₀ large (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (le_self_pow₀ large (by decide : (4 : ℕ) ≠ 0)) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (le_self_pow₀ large (by decide : (6 : ℕ) ≠ 0)) (sq_nonneg _))

theorem gain_exists (regular : vec ≠ 0) : ∃ factor > 0, gauge vec factor = 1 := by
  obtain ⟨arg, nonneg, eq⟩ := intermediate_value_Ici (a := 0) (f := gauge vec) (by unfold gauge; fun_prop)
    (gauge_infty regular) (show (1 : ℝ) ∈ Ici (gauge vec 0) by norm_num [gauge])
  refine ⟨arg, lt_of_le_of_ne nonneg ?_, eq⟩
  rintro rfl
  norm_num [gauge] at eq

def gain (vec : Ray) := if regular : vec ≠ 0 then (gain_exists regular).choose else 0

def direction (vec : Ray) := dilate (gain vec) vec

def embed (vec : Ray) : Space := ((gain vec)⁻¹, direction vec)

theorem gain_spec (regular : vec ≠ 0) : 0 < gain vec ∧ gauge vec (gain vec) = 1 := by
  rw [gain, dite_eq_left regular]
  exact (gain_exists regular).choose_spec

theorem gain_unique (regular : vec ≠ 0) (pos : 0 < factor) (unit : gauge vec factor = 1) :
    gain vec = factor := (gauge_mono regular).injOn (gain_spec regular).1.le pos.le
      ((gain_spec regular).2.trans unit.symm)

theorem unit_direction (regular : vec ≠ 0) : squared (direction vec) = 1 := by
  rw [direction, ← gauge_eq, (gain_spec regular).2]

theorem direction_mem (regular : vec ≠ 0) (nonneg : 0 ≤ vec.2.2) : direction vec ∈ hemisphere :=
  ⟨unit_direction regular, mul_nonneg (pow_nonneg (gain_spec regular).1.le _) nonneg⟩

theorem gain_dilate (positive : 0 < factor) (regular : vec ≠ 0) :
    gain (dilate factor vec) = gain vec / factor := by
  apply gain_unique (dilate_ne positive.ne' regular) (div_pos (gain_spec regular).1 positive)
  rw [gauge_eq, dilate_mul, div_mul_cancel₀ _ positive.ne', ← gauge_eq, (gain_spec regular).2]

theorem direction_dilate (positive : 0 < factor) (regular : vec ≠ 0) :
    direction (dilate factor vec) = direction vec := by
  rw [direction, gain_dilate positive regular, dilate_mul, div_mul_cancel₀ _ positive.ne', direction]

theorem project_embed (regular : vec ≠ 0) : projection (embed vec) = vec := by
  change dilate (gain vec)⁻¹ (dilate (gain vec) vec) = vec
  rw [dilate_mul, inv_mul_cancel₀ (gain_spec regular).1.ne', dilate_one]

theorem embed_project {point : Space} (positive : 0 < point.1) (unit : squared point.2 = 1) :
    embed (projection point) = point := by
  have regular : point.2 ≠ 0 := fun zero => by rw [zero] at unit; norm_num [squared] at unit
  have eq : gain point.2 = 1 := gain_unique regular one_pos (by rw [gauge_eq, dilate_one, unit])
  rw [embed, projection, direction_dilate positive regular, gain_dilate positive regular,
    direction, eq, dilate_one, one_div, inv_inv]

theorem exceptional (vec : Ray) : projection (0, vec) = 0 := dilate_zero vec

theorem gain_continuous (regular : vec ≠ 0) : ContinuousAt gain vec := by
  have cont (bound : ℝ) : Continuous (fun point => gauge point bound) := by unfold gauge; fun_prop
  have near := (continuousAt_id (x := vec)).eventually_ne regular
  obtain ⟨positive, value⟩ := gain_spec regular
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro bound below
    rcases lt_or_ge bound 0 with negative | nonneg
    · filter_upwards [near] with arg nz using negative.trans (gain_spec nz).1
    have gt : gauge vec bound < 1 := (gauge_mono regular nonneg positive.le below).trans_eq value
    filter_upwards [near, ((cont bound).tendsto vec).eventually_lt_const gt] with arg nz lt
    exact ((gauge_mono nz).lt_iff_lt nonneg (gain_spec nz).1.le).mp (lt.trans_eq (gain_spec nz).2.symm)
  · intro bound above
    have nonneg := (positive.trans above).le
    have gt : 1 < gauge vec bound := value.symm.trans_lt (gauge_mono regular positive.le nonneg above)
    filter_upwards [near, ((cont bound).tendsto vec).eventually_const_lt gt] with arg nz lt
    exact ((gauge_mono nz).lt_iff_lt (gain_spec nz).1.le nonneg).mp ((gain_spec nz).2.trans_lt lt)

theorem direction_continuous (regular : vec ≠ 0) : ContinuousAt direction vec := by
  have cont := gain_continuous regular
  unfold direction dilate
  fun_prop

theorem embed_continuous (regular : vec ≠ 0) : ContinuousAt embed vec :=
  ((gain_continuous regular).inv₀ (gain_spec regular).1.ne').prodMk_nhds (direction_continuous regular)

theorem radius_zero {Index : Type*} {along : Filter Index} {data : Index → Ray}
    (limit : Tendsto data along (𝓝 0)) (regular : ∀ᶠ idx in along, data idx ≠ 0) :
    Tendsto (fun idx => (embed (data idx)).1) along (𝓝 0) := by
  have growth : Tendsto (gain ∘ data) along atTop := by
    refine tendsto_atTop.mpr fun bound => ?_
    have cont : Continuous (fun point => gauge point (max bound 0)) := by unfold gauge; fun_prop
    have le : gauge 0 (max bound 0) < 1 := by norm_num [gauge]
    filter_upwards [regular, ((cont.tendsto 0).comp limit).eventually_lt_const le] with idx nz below
    refine (le_max_left bound 0).trans (le_of_lt ?_)
    exact ((gauge_mono nz).lt_iff_lt (le_max_right ..) (gain_spec nz).1.le).mp
      (below.trans_eq (gain_spec nz).2.symm)
  exact tendsto_inv_atTop_zero.comp growth

end LongestPeriod.Blowup
