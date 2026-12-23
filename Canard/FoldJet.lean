module

public import Canard.FoldDivision

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace LongestPeriod

structure FoldJet (fast func : ℝ → ℝ) (fold height : ℝ) (order : ℕ) (coeff : ℝ) (core tail : ℝ → ℝ) : Prop where
  center : ContDiff ℝ ∞ core
  smooth : ContDiff ℝ ∞ tail
  start : core 0 = func fold
  value : tail fold = coeff / 2 ^ order
  split : ∀ pos, phi fast fold (pos - fold) ∈ foldBand →
    func pos = core (height - fast pos) + (pos - fold) ^ (2 * order + 1) * tail pos

variable {fast slow func next core tail : ℝ → ℝ} {fold height lower upper coeff : ℝ} {order : ℕ}

theorem foldBand_open : IsOpen foldBand := isOpen_Ioo

theorem H1.near_phi (shape : H1 fast fold height) (units : Normalized fast slow fold) :
    ∀ᶠ pos in 𝓝 fold, phi fast fold (pos - fold) ∈ foldBand := by
  have near := (shape.phi_smooth.continuous.tendsto 0).comp
    (show Tendsto (fun pos => pos - fold) (𝓝 fold) (𝓝 0) by simpa using (tendsto_id (x := 𝓝 fold)).sub_const fold)
  rw [shape.phi_zero units] at near
  exact near.eventually (foldBand_open.eventually_mem (by norm_num [foldBand]))

theorem FoldOrder.reduce (approx : FoldOrder fast func fold height (order + 1) coeff)
    (shape : H1 fast fold height) (units : Normalized fast slow fold)
    (divided : ∀ pos, phi fast fold (pos - fold) ∈ foldBand →
      func pos = func fold + (height - fast pos) * next pos) : FoldOrder fast next fold height order coeff := by
  have within := shape.near_phi units
  refine Tendsto.congr' ?_ approx
  filter_upwards [self_mem_nhdsWithin, near_top shape.positive, shape.branch_limits.1.eventually within,
    shape.branch_limits.2.eventually within] with drop pos mem west east
  have positive : 0 < drop := pos
  have good := Ioo_subset_Icc_self mem
  rw [foldSecant, foldSecant, divided _ east, divided _ west, (shape.middle_spec good).2, (shape.left_spec good).2,
    sub_sub_cancel, add_sub_add_left_eq_sub, ← mul_sub, mul_div_assoc, pow_succ, ← div_div, mul_div_assoc,
    mul_div_cancel_left₀ _ positive.ne']

theorem FoldJet.lift (jet : FoldJet fast next fold height order coeff core tail) (shape : H1 fast fold height)
    (units : Normalized fast slow fold) (divided : ∀ pos, phi fast fold (pos - fold) ∈ foldBand →
      func pos = func fold + (height - fast pos) * next pos) :
    FoldJet fast func fold height (order + 1) coeff (fun drop => func fold + drop * core drop)
      (fun pos => phi fast fold (pos - fold) * tail pos) := by
  have reg := jet.center
  have cont := jet.smooth
  have curve := shape.phi_smooth
  refine ⟨by fun_prop, by fun_prop, by simp, ?_, ?_⟩
  · rw [sub_self, shape.phi_zero units, jet.value, pow_succ]
    ring
  intro pos mem
  have identity := shape.fold_expand (pos - fold)
  rw [add_sub_cancel] at identity
  rw [divided _ mem, jet.split _ mem, identity, sub_sub_cancel,
    show 2 * (order + 1) + 1 = 2 * order + 1 + 2 by omega, pow_add]
  ring

theorem FoldOrder.jet (approx : FoldOrder fast func fold height order coeff) (shape : H1 fast fold height)
    (units : Normalized fast slow fold) (smooth : ContDiff ℝ ∞ func) :
    ∃ core tail, FoldJet fast func fold height order coeff core tail := by
  induction order generalizing func with
  | zero =>
    refine ⟨fun _ => func fold, dslope func fold, contDiff_const, smooth_dslope smooth fold, rfl, ?_, ?_⟩
    · rw [dslope_same, approx.derivative shape smooth]; simp
    intro pos _
    simp only [Nat.mul_zero, zero_add, pow_one, chord_mul, add_sub_cancel]
  | succ order earlier =>
    have zero : deriv func fold = 0 := by rw [approx.derivative shape smooth]; simp
    obtain ⟨next, regular, divided⟩ := fold_divide shape smooth zero
    obtain ⟨core, tail, jet⟩ := earlier (approx.reduce shape units divided) regular
    exact ⟨_, _, jet.lift shape units divided⟩

theorem LocalData.jet (inputs : LocalData fast slow fold height lower upper order coeff) :
    ∃ core tail : ℝ → ℝ, ContDiff ℝ ∞ core ∧ ContDiff ℝ ∞ tail ∧ core 0 = 1 ∧ tail fold = coeff / 2 ^ order ∧
      ∀ pos, phi fast fold (pos - fold) ∈ foldBand → -slow pos ∈ foldBand →
        density slow 0 pos = core (height - fast pos) + (pos - fold) ^ (2 * order + 1) * tail pos := by
  obtain ⟨safe, smooth, agrees⟩ := smooth_reciprocal
  have one : (1 : ℝ) ∈ foldBand := by norm_num [foldBand]
  have atFold : -slow fold ∈ foldBand := inputs.units.2.symm ▸ one
  have same (pos : ℝ) (mem : -slow pos ∈ foldBand) : density slow 0 pos = safe (-slow pos) := by
    rw [density, zero_sub, agrees _ mem]
  have near := (inputs.bias.smooth.continuous.neg.tendsto fold).eventually (foldBand_open.eventually_mem atFold)
  have regular : ContDiff ℝ ∞ (fun pos => safe (-slow pos)) := smooth.comp inputs.bias.smooth.neg
  have approx := inputs.finite.fold_order.congr inputs.shape (next := fun pos => safe (-slow pos)) (near.mono same)
  obtain ⟨core, tail, jet⟩ := approx.jet inputs.shape inputs.units regular
  refine ⟨_, _, jet.center, jet.smooth, ?_, jet.value, fun pos mem good => (same _ good).trans (jet.split pos mem)⟩
  exact jet.start.trans (by rw [agrees _ atFold, inputs.units.2, inv_one])

end LongestPeriod
