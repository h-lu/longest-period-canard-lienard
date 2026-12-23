module

public import Canard.Oval

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Competitor

structure Turn (func : ℝ → ℝ) (start stop mark : ℝ) : Prop where
  inside : mark ∈ Ioo start stop
  hit : func mark = 0
  before : ∀ time ∈ Ico start mark, func time < 0
  after : ∀ time ∈ Ioc mark stop, 0 < func time

theorem single_turn {func : ℝ → ℝ} {start stop : ℝ} (cont : Continuous func) (order : start < stop)
    (negative : func start < 0) (positive : 0 < func stop)
    (slope : ∀ time ∈ Ioo start stop, func time = 0 → 0 < deriv func time) :
    ∃ mark, Turn func start stop mark := by
  have internal {time : ℝ} (mem : time ∈ Icc start stop) (zero : func time = 0) : time ∈ Ioo start stop := by
    exact ⟨mem.1.lt_of_ne (fun eq => negative.ne ((congrArg func eq).trans zero)),
      mem.2.lt_of_ne (fun eq => positive.ne ((congrArg func eq).symm.trans zero).symm)⟩
  have unique {first last : ℝ} (one : first ∈ Icc start stop) (two : last ∈ Icc start stop)
      (early : func first = 0) (late : func last = 0) (ordered : first < last) : False := by
    obtain ⟨next, here, zero, side⟩ := negative_gap cont.neg ordered (neg_eq_zero.mpr early)
      (neg_eq_zero.mpr late) (by rw [deriv.neg]; exact neg_neg_of_pos (slope _ (internal one early) early))
    have hit : func next = 0 := neg_eq_zero.mp zero
    have inside := internal ⟨one.1.trans here.1.le, here.2.trans two.2⟩ hit
    have sign := eventually_nhdsWithin_sign_eq_of_deriv_pos (slope _ inside hit) hit
    obtain ⟨point, near, middle⟩ := ((sign.filter_mono (nhdsWithin_le_nhds (s := Iio next))).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT here.1))).exists
    exact (neg_neg_iff_pos.mp (side _ middle)).not_ge
      (sign_eq_neg_one_iff.mp (near.trans (sign_neg (sub_neg.mpr middle.2)))).le
  obtain ⟨mark, mem, hit⟩ := intermediate_value_Icc order.le cont.continuousOn (show 0 ∈ Icc (func start) (func stop)
    from ⟨negative.le, positive.le⟩)
  refine ⟨mark, internal mem hit, hit, ?_, ?_⟩
  · intro time here
    by_contra! bad
    obtain ⟨point, sub, zero⟩ := intermediate_value_Icc here.1 cont.continuousOn ⟨negative.le, bad⟩
    exact unique ⟨sub.1, sub.2.trans (here.2.le.trans mem.2)⟩ mem zero hit (sub.2.trans_lt here.2)
  intro time here
  by_contra! bad
  obtain ⟨point, sub, zero⟩ := intermediate_value_Icc here.2 cont.continuousOn ⟨bad, positive.le⟩
  exact unique mem ⟨mem.1.trans (here.1.le.trans sub.1), sub.2⟩ hit zero (here.1.trans_le sub.1)

def velocity (fast : ℝ → ℝ) (path : ℝ → Plane) (time : ℝ) := crossingSpeed fast (path time)

variable {fast slow : ℝ → ℝ} {fold height lower upper eps bias center duration peak west east : ℝ}
  {trace : Set Plane} {path : ℝ → Plane}

theorem velocity_diff (shape : H1 fast fold height) (sol : Solves (field fast slow eps bias) path) (time : ℝ) :
    HasDerivAt (velocity fast path) (eps * (bias - slow (abscissa path time)) -
      deriv fast (abscissa path time) * velocity fast path time) time :=
  (sol.vertical time).sub ((shape.diff (abscissa path time)).hasDerivAt.comp time (sol.horizontal time))

structure Turns (fast slow : ℝ → ℝ) (eps bias center duration peak west east : ℝ) (path : ℝ → Plane) : Prop
    extends Oval fast slow eps bias center duration peak path where
  outward : Turn (velocity fast path) 0 peak west
  inward : Turn (-(velocity fast path)) peak duration east

theorem Oval.turns (oval : Oval fast slow eps bias center duration peak path) (shape : H1 fast fold height)
    (control : H2 slow fold lower upper) (member : bias ∈ Icc lower upper) :
    ∃ west east, Turns fast slow eps bias center duration peak west east path := by
  have cont := continuous_iff_continuousAt.mpr fun time => (velocity_diff shape oval.sol time).continuousAt
  have lowerHit : velocity fast path 0 < 0 := sub_neg.mpr (oval.base.symm ▸ oval.below : altitude path 0 < fast (abscissa path 0))
  have upperHit : 0 < velocity fast path peak := sub_pos.mpr (oval.crown.symm ▸ oval.above : fast (abscissa path peak) < altitude path peak)
  have endHit : velocity fast path duration < 0 := by simpa only [velocity, oval.closed] using lowerHit
  obtain ⟨west, one⟩ := single_turn cont oval.inside.1 lowerHit upperHit (by
    intro time mem zero
    rw [(velocity_diff shape oval.sol time).deriv, zero, mul_zero, sub_zero]
    exact mul_pos oval.positive (sub_pos.mpr ((control.sign member oval.root _).1 (oval.left _ mem))))
  obtain ⟨east, two⟩ := single_turn cont.neg oval.inside.2 (neg_neg_of_pos upperHit) (neg_pos.mpr endHit) (by
    intro time mem zero
    rw [deriv.neg, (velocity_diff shape oval.sol time).deriv, neg_eq_zero.mp zero, mul_zero, sub_zero]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg oval.positive (sub_neg.mpr ((control.sign member oval.root _).2
      (oval.right _ mem)))))
  exact ⟨west, east, oval, one, two⟩

theorem turns_exist (shape : H1 fast fold height) (control : H2 slow fold lower upper) (positive : 0 < eps)
    (member : bias ∈ Icc lower upper) (root : slow center = bias) (cycle : Cycle (field fast slow eps bias) trace duration) :
    ∃ path peak west east, range path = trace ∧ Turns fast slow eps bias center duration peak west east path := by
  obtain ⟨curve, top, image, oval⟩ := oval_exists shape control positive member root cycle
  obtain ⟨first, last, turns⟩ := oval.turns shape control member
  exact ⟨curve, top, first, last, image, turns⟩

end LongestPeriod.Competitor
