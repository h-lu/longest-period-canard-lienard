module

public import Canard.CentralTransport
public import Canard.BiasExpansion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Central

def MatchedAt (fast slow : ℝ → ℝ) (eps bias cap low high first last : ℝ) : Prop :=
  ∃ left right, Pair fast slow eps bias cap low high left right ∧ left 0 = right 0 ∧
    left cap = first ∧ right cap = last

def Matchable (fast slow : ℝ → ℝ) (cap low high scale radius eps : ℝ) : Prop :=
  ∀ first last, EndData fast slow cap scale radius eps (-1) first →
    EndData fast slow cap scale radius eps 1 last →
    ∃ bias, |bias| < scale * eps ∧ MatchedAt fast slow eps bias cap low high (first bias) (last bias)

def Varies (endpoint : ℝ → ℝ) (scale eps bound : ℝ) :=
  ∀ bias ∈ window scale eps, ∀ target ∈ window scale eps,
    |endpoint bias - endpoint target| ≤ bound * |bias - target|

variable {fast slow first last : ℝ → ℝ} {fold height lower upper cap low high room scale radius eps bias target : ℝ}
  {beginning finish otherBegin otherFinish edge bound : ℝ}

theorem MatchedAt.matches (matchData : MatchedAt fast slow eps bias cap low high beginning finish) :
    Matches fast slow eps bias cap low high := by
  obtain ⟨left, right, pair, agrees, _⟩ := matchData
  exact ⟨left, right, pair, agrees⟩

theorem MatchedAt.one_sided (matchData : MatchedAt fast slow eps bias cap low high beginning finish)
    (other : MatchedAt fast slow eps target cap low high otherBegin otherFinish)
    (band : Band slow cap low high) (positive : 0 < eps) (small : |bias| ≤ scale * eps) (long : √eps ≤ cap)
    (one : |beginning - otherBegin| ≤ edge) (two : |finish - otherFinish| ≤ edge) :
    bias - target ≤ cost eps cap low high scale * edge := by
  obtain ⟨left, right, pair, eq, rfl, rfl⟩ := matchData
  obtain ⟨otherLeft, otherRight, second, same, rfl, rfl⟩ := other
  by_contra! margin
  have lt := pair.compare second band positive small long one two margin
  simp [eq, same] at lt

theorem MatchedAt.stability (matchData : MatchedAt fast slow eps bias cap low high beginning finish)
    (other : MatchedAt fast slow eps target cap low high otherBegin otherFinish)
    (band : Band slow cap low high) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (near : |target| ≤ scale * eps) (long : √eps ≤ cap)
    (one : |beginning - otherBegin| ≤ edge) (two : |finish - otherFinish| ≤ edge) :
    |bias - target| ≤ cost eps cap low high scale * edge := by
  have forward := matchData.one_sided other band positive small long one two
  have reverse := other.one_sided matchData band positive near long ((abs_sub_comm ..).trans_le one)
    ((abs_sub_comm ..).trans_le two)
  exact abs_le.mpr ⟨by linarith, forward⟩

theorem MatchedAt.unique (matchData : MatchedAt fast slow eps bias cap low high (first bias) (last bias))
    (other : MatchedAt fast slow eps target cap low high (first target) (last target))
    (band : Band slow cap low high) (positive : 0 < eps) (small : |bias| ≤ scale * eps)
    (near : |target| ≤ scale * eps) (long : √eps ≤ cap) (one : Varies first scale eps bound)
    (two : Varies last scale eps bound) (flat : cost eps cap low high scale * bound < 1) : bias = target := by
  have start := abs_le.mp small
  have stop := abs_le.mp near
  have estimate := matchData.stability other band positive small near long (one _ start _ stop) (two _ start _ stop)
  rw [← mul_assoc] at estimate
  by_contra ne
  exact (mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr ne)) flat).not_ge estimate

theorem Solvable.matchable (solvable : Solvable fast slow cap low high scale radius eps)
    (band : Band slow cap low high) (positive : 0 < eps) (long : √eps ≤ cap) (large : 0 < scale)
    {error : ℝ} (test : Approximation fast slow eps 0 cap low high error (principal fast slow))
    (margin : error + cost eps cap low high scale * high < scale * eps) :
    Matchable fast slow cap low high scale radius eps := by
  intro first last beginData endData
  obtain ⟨left, minus⟩ := solvable.family band positive (by norm_num) beginData
  obtain ⟨right, plus⟩ := solvable.family band positive abs_one endData
  let gap := fun bias => left bias 0 - right bias 0
  have start := left_mem_Icc.mpr band.length.le
  have cont : ContinuousOn gap (window scale eps) := (minus.continuous 0 start).sub (plus.continuous 0 start)
  have pair (bias : ℝ) (mem : bias ∈ window scale eps) :
      Pair fast slow eps bias cap low high (left bias) (right bias) := ⟨minus.graphs _ mem, plus.graphs _ mem⟩
  have order : -(scale * eps) ≤ scale * eps := by linarith [mul_pos large positive]
  have leftIn := left_mem_Icc.mpr order
  have rightIn := right_mem_Icc.mpr order
  have neg : gap (-(scale * eps)) < 0 := by
    have result := (pair _ leftIn).sign_of_margin test band positive (abs_le.mpr leftIn) long
      (sign := -1) (by norm_num) (by simpa using margin)
    simpa [gap] using result
  have pos : 0 < gap (scale * eps) := by
    simpa [gap] using (pair _ rightIn).sign_of_margin test band positive (abs_le.mpr rightIn) long
      abs_one (by simpa using margin)
  obtain ⟨bias, interior, root⟩ := intermediate_value_Ioo order cont (show (0 : ℝ) ∈ _ from ⟨neg, pos⟩)
  have inside := Ioo_subset_Icc_self interior
  exact ⟨bias, abs_lt.mpr interior, left bias, right bias, pair bias inside, sub_eq_zero.mp root,
    minus.terminal _ inside, plus.terminal _ inside⟩

theorem Corridor.matchable (corridor : Corridor fast slow cap low high room)
    (shape : H1 fast fold height) (control : H2 slow fold lower upper) (inside : fold < -cap) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ scale ≥ threshold, ∃ radius : ℝ, 0 < radius ∧
      ∀ᶠ eps : ℝ in 𝓝[>] 0, Matchable fast slow cap low high scale radius eps := by
  obtain ⟨bound, pos, test⟩ := corridor.principal_test shape control inside
  refine ⟨bound + 1, by positivity, ?_⟩
  intro scale large
  obtain ⟨radius, good, transport⟩ := corridor.transport shape control inside scale
  refine ⟨radius, good, ?_⟩
  filter_upwards [self_mem_nhdsWithin, corridor.toBand.long, transport,
    corridor.toBand.cost_small scale high 1] with eps mem long solvable flat
  have positive : 0 < eps := mem
  apply solvable.matchable corridor.toBand positive long (by linarith) (test _ positive)
  rw [pow_one] at flat
  linarith [mul_le_mul_of_nonneg_right large positive.le]

theorem Matchable.unique (matchable : Matchable fast slow cap low high scale radius eps)
    (band : Band slow cap low high) (positive : 0 < eps) (long : √eps ≤ cap)
    (beginData : EndData fast slow cap scale radius eps (-1) first)
    (endData : EndData fast slow cap scale radius eps 1 last)
    (one : Varies first scale eps bound) (two : Varies last scale eps bound)
    (flat : cost eps cap low high scale * bound < 1) :
    ∃ bias, |bias| < scale * eps ∧ MatchedAt fast slow eps bias cap low high (first bias) (last bias) ∧
      ∀ target, |target| ≤ scale * eps →
        MatchedAt fast slow eps target cap low high (first target) (last target) → target = bias := by
  obtain ⟨bias, small, result⟩ := matchable first last beginData endData
  exact ⟨bias, small, result, fun _ near other => other.unique result band positive near small.le long one two flat⟩

theorem Band.polynomial_flat (band : Band slow cap low high) (scale factor : ℝ) (degree : ℕ) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, cost eps cap low high scale * (factor / eps ^ degree) < 1 := by
  filter_upwards [self_mem_nhdsWithin, band.cost_small scale factor degree] with eps mem small
  have pos : 0 < eps := mem
  rwa [← mul_div_assoc, div_lt_one (pow_pos pos degree)]

end LongestPeriod.Central
