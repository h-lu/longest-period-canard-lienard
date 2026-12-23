module

public import Canard.SpeedGauge

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

structure Reach (high limit ratio amount width : ℝ) : Prop where
  positive : 0 < amount
  wide : 0 < width
  small : width ≤ 1
  loss : (ratio * high / amount + 2 * limit) * width ≤ amount / 4

structure Moving (fast : ℝ → ℝ) (path : ℝ → Plane) (start stop : ℝ) : Prop where
  between : MapsTo (abscissa path) (uIcc start stop) (uIcc (abscissa path start) (abscissa path stop))
  regular : ∀ time ∈ uIoo start stop, velocity fast path time ≠ 0

variable {fast slow : ℝ → ℝ} {fold height edge size slope limit eps bias center low high ratio amount width
  start stop early late : ℝ} {path : ℝ → Plane}

theorem reach_exists (big : 0 < high) (large : 0 < limit) (positive : 0 < ratio) (pos : 0 < amount) :
    ∃ width, Reach high limit ratio amount width := by
  have cap : 0 < ratio * high / amount + 2 * limit := by positivity
  refine ⟨min 1 (amount / 4 / (ratio * high / amount + 2 * limit)), pos, by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ cap).mp (min_le_right _ _)

theorem Reach.shrink (reach : Reach high limit ratio amount width) {smaller : ℝ} (pos : 0 < smaller)
    (less : smaller ≤ width) (big : 0 < high) (large : 0 < limit) (positive : 0 < ratio) :
    Reach high limit ratio amount smaller := by
  have := reach.positive
  exact ⟨reach.positive, pos, less.trans reach.small, (mul_le_mul_of_nonneg_left less (by positivity)).trans reach.loss⟩

theorem moving_of_mono (one : start ∈ Icc early late) (two : stop ∈ Icc early late)
    (increasing : StrictMonoOn (abscissa path) (Icc early late))
    (regular : ∀ time ∈ Ioo early late, 0 < velocity fast path time) : Moving fast path start stop :=
  ⟨(increasing.monotoneOn.mono (uIcc_subset_Icc one two)).mapsTo_uIcc,
    fun time mem => (regular time (uIoo_subset_Ioo one two mem)).ne'⟩

theorem moving_of_anti (one : start ∈ Icc early late) (two : stop ∈ Icc early late)
    (decreasing : StrictAntiOn (abscissa path) (Icc early late))
    (regular : ∀ time ∈ Ioo early late, velocity fast path time < 0) : Moving fast path start stop :=
  ⟨(decreasing.antitoneOn.mono (uIcc_subset_Icc one two)).mapsTo_uIcc,
    fun time mem => (regular time (uIoo_subset_Ioo one two mem)).ne⟩

theorem Moving.close (move : Moving fast path start stop) (initial : abscissa path start = center)
    (near : |abscissa path stop - center| ≤ width) {time : ℝ} (mem : time ∈ uIcc start stop) :
    |abscissa path time - center| ≤ width := by
  have here := move.between mem
  rw [initial] at here
  rcases mem_uIcc.mp here with right | left
  · rw [abs_of_nonneg (sub_nonneg.mpr right.1)]
    exact (sub_le_sub_right right.2 _).trans ((le_abs_self _).trans near)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr left.2)]
  exact (sub_le_sub_left left.1 _).trans (abs_sub_le_iff.mp near).2

theorem Cage.speed_bound (cage : Cage fast slow eps bias center size low high path)
    (root : slow center = bias) (time : ℝ) : |bias - slow (abscissa path time)| ≤ |abscissa path time - center| * high := by
  have chord := cage.chord _ (cage.stay time).1
  rw [abs_sub_comm, ← root, ← chord_mul, abs_mul, abs_of_pos (cage.positive.trans_le chord.1)]
  exact mul_le_mul_of_nonneg_left chord.2 (abs_nonneg _)

theorem Cage.transfer (cage : Cage fast slow eps bias center size low high path)
    (shape : H1 fast fold height) (stiff : Stiffness fast edge size slope limit) (root : slow center = bias)
    (sol : Solves (field fast slow eps bias) path) (positive : 0 < ratio) (scale : eps ≤ ratio * center ^ 2)
    (reach : Reach high limit ratio amount width) (move : Moving fast path start stop)
    (initial : abscissa path start = center) (highSpeed : 2 * (amount * center ^ 2) ≤ |velocity fast path start|)
    (near : |abscissa path stop - center| ≤ width * |center|) : amount * center ^ 2 ≤ |velocity fast path stop| := by
  have mass := reach.positive
  have fastBound := stiff.upper
  have large := cage.high_pos
  have square := pos_of_mul_pos_right (cage.small.1.trans_le scale) positive.le
  have nonzero : 0 < amount * center ^ 2 := mul_pos mass square
  let rate := ratio * high / amount + 2 * limit
  have ratePos : 0 < rate := by unfold rate; positivity
  refine gauge_propagates (coord := abscissa path) (cost := rate * |center|) (start := start) nonzero
    (fun time => (sol.horizontal time).differentiableAt) (fun time => (velocity_diff shape sol time).differentiableAt)
    highSpeed ?_ ?_
  · intro time mem
    have bound := move.close initial near (uIoo_subset_uIcc_self mem)
    have dist := bound.trans (mul_le_of_le_one_left (abs_nonneg _) reach.small)
    have pos : |abscissa path time| ≤ 2 * |center| := by
      linarith [abs_sub_abs_le_abs_sub (abscissa path time) center]
    have diff := (stiff.gentle _ (cage.stay time).1).trans (mul_le_mul_of_nonneg_left pos fastBound.le)
    have drift := (cage.speed_bound root time).trans (mul_le_mul_of_nonneg_right dist large.le)
    have one : |eps * (bias - slow (abscissa path time))| ≤
        ratio * high / amount * |center| * (amount * center ^ 2) := by
      rw [abs_mul, abs_of_pos cage.small.1]
      exact (mul_le_mul scale drift (abs_nonneg _) (cage.small.1.trans_le scale).le).trans_eq (by field_simp)
    rw [show deriv (abscissa path) time = velocity fast path time from (sol.horizontal time).deriv,
      (velocity_diff shape sol time).deriv]
    refine ⟨move.regular time mem, ?_⟩
    unfold rate
    rw [add_mul]
    apply gauge_ratio nonzero (by positivity) (by positivity)
    apply (abs_sub _ _).trans
    rw [abs_mul (deriv fast _)]
    exact add_le_add one (mul_le_mul_of_nonneg_right (diff.trans_eq (by ring)) (abs_nonneg _))
  rw [initial]
  apply (mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ rate * |center|)).trans
  calc
    _ = rate * width * center ^ 2 := by rw [← sq_abs center]; ring
    _ ≤ amount / 4 * center ^ 2 := mul_le_mul_of_nonneg_right reach.loss square.le
    _ = _ := by ring

end LongestPeriod.Competitor
