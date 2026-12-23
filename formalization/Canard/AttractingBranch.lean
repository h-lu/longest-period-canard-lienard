module

public import Canard.AiryProfile

@[expose] public section
noncomputable section
open Filter Topology Set
namespace LongestPeriod.Airy

def Tracks (path : ℝ → ℝ) : Prop :=
  Tendsto (fun height => path height / √(-height)) atBot (𝓝 (-√2))

def RiccatiBelow (path : ℝ → ℝ) (stop : ℝ) : Prop :=
  ∀ height < stop, HasDerivAt path (height + path height ^ 2 / 2) height

variable {first second : ℝ → ℝ} {stop : ℝ}

theorem Tracks.negative (tracks : Tracks first) : ∀ᶠ arg in atBot, first arg ≤ -1 := by
  have root : 1 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have limit := tracks.eventually_lt_const (neg_lt_neg root)
  filter_upwards [limit, eventually_lt_atBot (-1 : ℝ)] with point ratio below
  have gt : 1 < √(-point) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  rw [div_lt_iff₀ (zero_lt_one.trans gt)] at ratio
  linarith

def weightedSquare (first second : ℝ → ℝ) (arg : ℝ) := Real.exp arg * (first arg - second arg) ^ 2

theorem weightedSquare_limit (left : Tracks first) (right : Tracks second) :
    Tendsto (weightedSquare first second) atBot (𝓝 0) := by
  have decay : Tendsto (fun point : ℝ => -point * Real.exp point) atBot (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, neg_neg] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
  have limit := decay.mul ((left.sub right).pow 2)
  rw [zero_mul] at limit
  apply limit.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with point neg
  rw [← sub_div, div_pow, Real.sq_sqrt (neg_nonneg.mpr neg.le)]
  unfold weightedSquare
  field_simp [neg.ne]

theorem tracking_unique (firstEq : RiccatiBelow first stop) (secondEq : RiccatiBelow second stop)
    (left : Tracks first) (right : Tracks second) : EqOn first second (Iio stop) := by
  intro height inside
  obtain ⟨early, bounds⟩ := eventually_atBot.mp
    (left.negative.and (right.negative.and (eventually_le_atBot height)))
  have before := (bounds early le_rfl).2.2
  have diff (point : ℝ) (member : point ≤ early) :
      HasDerivAt (weightedSquare first second)
        ((1 + first point + second point) * weightedSquare first second point) point := by
    have lt : point < stop := (member.trans before).trans_lt inside
    apply ((Real.hasDerivAt_exp point).mul
      (((firstEq point lt).sub (secondEq point lt)).fun_pow 2)).congr_deriv
    simp only [weightedSquare, Pi.sub_apply]
    ring
  have anti : AntitoneOn (weightedSquare first second) (Iic early) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic ..)
      (fun point member => (diff point member).continuousAt.continuousWithinAt)
      (fun point member => (diff point (interior_subset member)).hasDerivWithinAt) ?_
    intro point member
    obtain ⟨firstLe, secondLe, _⟩ := bounds point (interior_subset member)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have vanishes : weightedSquare first second early ≤ 0 :=
    ge_of_tendsto (weightedSquare_limit left right) ((eventually_le_atBot early).mono
      fun _ le => anti le (mem_Iic.mpr le_rfl) le)
  have same : first early = second early := by
    have zero := le_antisymm vanishes (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (Real.exp_pos _).ne'))
  have separation := riccati_separation before
    (fun point member => firstEq point (member.2.trans_lt inside))
    (fun point member => secondEq point (member.2.trans_lt inside)) height (right_mem_Icc.mpr before)
  exact sub_eq_zero.mp (by simpa only [same, sub_self, mul_zero] using separation)

def canonical : Principal := Classical.choice principal_exists

def airyX := profile canonical.value canonical.slope

def airyPole := exitHeight canonical.value

theorem attracting_branch : 0 < airyPole ∧ RiccatiBelow airyX airyPole ∧ Tracks airyX ∧
    Tendsto airyX (𝓝[<] airyPole) atTop ∧
    ∀ path, RiccatiBelow path airyPole → Tracks path → EqOn path airyX (Iio airyPole) := by
  have equation : RiccatiBelow airyX airyPole := fun _ below => canonical.profile_diff below
  exact ⟨canonical.equation.exit_pos canonical.unit, equation, canonical.tracks,
    canonical.equation.pole canonical.unit, fun _ diff tracks => tracking_unique diff equation tracks canonical.tracks⟩

theorem normalization_independent {value rate : ℝ → ℝ} (eq : Equation value rate)
    (decay : Tendsto value atTop (𝓝 0)) (nontrivial : ∃ point, value point ≠ 0) :
    IsGreatest {point | value point = 0} (root canonical.value) ∧
    profile value rate = airyX := by
  have relation := canonical.proportional eq decay
  obtain ⟨point, changed⟩ := nontrivial
  have nonzero : value 0 ≠ 0 := fun zero => changed ((relation point).trans (by rw [zero, zero_mul]))
  have slopeEq (arg : ℝ) : rate arg = value 0 * canonical.slope arg :=
    (eq.first arg).unique (((canonical.equation.first arg).const_mul (value 0)).congr_of_eventuallyEq
      (Eventually.of_forall relation))
  constructor
  · have roots : {point | value point = 0} = {point | canonical.value point = 0} := by
      ext arg
      simp only [mem_ofPred_eq, relation arg, mul_eq_zero, nonzero, false_or]
    rw [roots]
    exact canonical.largest
  · ext height
    rw [profile, airyX, profile, slopeEq, relation (argument height), mul_div_mul_left _ _ nonzero]

end LongestPeriod.Airy
