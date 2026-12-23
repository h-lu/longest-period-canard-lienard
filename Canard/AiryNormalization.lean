module

public import Canard.ExitHeight
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Airy

def initialAi : ℝ := 1 / (3 ^ (2/3 : ℝ) * Real.Gamma (2/3))

def ai (point : ℝ) := initialAi * canonical.value point

def alphaOne := root canonical.value

theorem initial_positive : 0 < initialAi := by
  have gt := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2/3)
  unfold initialAi
  positivity

theorem ai_zero : ai 0 = initialAi := by rw [ai, canonical.unit, mul_one]

theorem ai_deriv : deriv ai = fun point => initialAi * canonical.slope point :=
  funext fun point => ((canonical.equation.first point).const_mul initialAi).deriv

theorem ai_equation : Equation ai (deriv ai) := by
  rw [ai_deriv]
  refine ⟨fun point => (canonical.equation.first point).const_mul initialAi, ?_⟩
  intro point
  apply ((canonical.equation.second point).const_mul initialAi).congr_deriv
  unfold ai; ring

theorem ai_decay : Tendsto ai atTop (𝓝 0) := by
  unfold ai
  simpa using canonical.tends_zero.const_mul initialAi

theorem ai_characterization (func : ℝ → ℝ) : func = ai ↔ Equation func (deriv func) ∧
    func 0 = initialAi ∧ Tendsto func atTop (𝓝 0) := by
  constructor
  · rintro rfl; exact ⟨ai_equation, ai_zero, ai_decay⟩
  · rintro ⟨eq, start, decay⟩
    ext point
    rw [canonical.proportional eq decay point, start, ai]

theorem ai_nontrivial : ∃ point, ai point ≠ 0 := ⟨0, ai_zero.trans_ne initial_positive.ne'⟩

theorem first_zero : IsGreatest {point | ai point = 0} alphaOne ∧ alphaOne < 0 :=
  ⟨(normalization_independent ai_equation ai_decay ai_nontrivial).1, canonical.equation.root_neg canonical.unit⟩

theorem pole_formula : airyPole = -(2 ^ (1/3 : ℝ)) * alphaOne := rfl

theorem airy_formula (height : ℝ) : airyX height =
    2 ^ (2/3 : ℝ) * deriv ai (-(2 ^ (-(1/3) : ℝ)) * height) /
      ai (-(2 ^ (-(1/3) : ℝ)) * height) := by
  rw [← (normalization_independent ai_equation ai_decay ai_nontrivial).2, explicit_profile]

theorem ai_regular {height : ℝ} (below : height < airyPole) : 0 < ai (argument height) :=
  mul_pos initial_positive (canonical.positive_above (argument_in.mpr below))

theorem Basis.exit_at_attractor (basis : Basis) : basis.exitMap (airyX 0) = airyPole := by
  have positive := scale_pos
  have slope : basis.startRate (airyX 0) 0 = canonical.slope 0 := by
    simp [startRate, airyX, profile, argument, canonical.unit, basis.firstRateAt, basis.secondRateAt]
    field_simp
  have same := ((basis.start_eq (airyX 0)).unique canonical.equation
    ((basis.start_unit _).trans canonical.unit.symm) slope).1
  rw [exitMap, firstRoot, same]
  rfl

end LongestPeriod.Airy
