module

public import Canard.BranchTransfer
public import Canard.RegularLimit

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace LongestPeriod.Branch

def arc (entry stop : ℝ) (path : ℝ → ℝ) := (fun clock => (path clock, entry - clock)) '' Icc 0 stop

def time (speed : ℝ → ℝ) (eps bias stop : ℝ) (path : ℝ → ℝ) :=
  ∫ clock in (0 : ℝ)..stop, (eps * (speed (path clock) - bias))⁻¹

def reflect (state : Plane) : Plane := (-state.1, state.2)

def mirror (fast : ℝ → ℝ) (pos : ℝ) := fast (-pos)

def reverseSpeed (slow : ℝ → ℝ) (pos : ℝ) := -slow (-pos)

variable {curve speed fast slow path : ℝ → ℝ} {eps bias entry initial lo hi small large cut delay length stop : ℝ}

theorem Track.physical (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (long : 0 < length) : TraceSegment (field curve speed eps bias) (arc entry length path)
      (path 0, entry) (path length, entry - length) (time speed eps bias length path) := by
  have pos (clock : ℝ) (mem : clock ∈ Icc 0 length) := mul_pos positive (box.speed_pos tiny (track.bounded mem))
  have cont := track.continuous
  have regular := box.regular.continuous
  have start : (path 0, entry) = (path 0, entry - 0) := by simp
  rw [start]
  apply time_change (curve := fun clock => (path clock, entry - clock))
    (rate := fun clock => (eps * (speed (path clock) - bias))⁻¹) long
  · refine ContinuousOn.inv₀ (by fun_prop) (fun _ mem => (pos _ mem).ne')
  · exact fun _ mem => inv_pos.mpr (pos _ mem)
  · intro clock mem
    apply ((track.equation clock mem).prodMk ((hasDerivAt_id' clock).const_sub entry)).congr_deriv
    have good := box.speed_pos tiny (track.bounded mem)
    ext <;> simp only [field, velocity, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
    ring

theorem Arrival.physical (arrival : Arrival curve speed eps bias entry initial lo hi cut delay length path stop)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small) (long : 0 < delay) :
    TraceSegment (field curve speed eps bias) (arc entry stop path) (initial, entry)
      (Central.point curve eps cut (datum curve eps entry cut stop)) (time speed eps bias stop path) := by
  have limit := long.trans arrival.inside.1
  have segment := (arrival.track.restrict ⟨limit.le, arrival.inside.2.le⟩).physical box positive tiny limit
  rw [arrival.start, arrival.hit] at segment
  simpa [Central.point, datum, mul_div_cancel₀ _ positive.ne'] using segment

theorem reverse_segment {trace : Set Plane} {start finish : Plane} {duration : ℝ}
    (segment : TraceSegment (field (mirror fast) (reverseSpeed slow) eps (-bias)) trace start finish duration) :
    TraceSegment (field fast slow eps bias) (reflect '' trace) (reflect finish) (reflect start) duration := by
  obtain ⟨long, trajectory, follows, rfl, rfl, rfl⟩ := segment
  apply TraceSegment.reverse
  refine ⟨long, reflect ∘ trajectory, ?_, rfl, rfl, (image_comp ..)⟩
  intro clock mem
  let rhs := field (mirror fast) (reverseSpeed slow) eps (-bias)
  have first : HasDerivAt (fun time => (trajectory time).1) (rhs (trajectory clock)).1 clock :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt clock (follows _ mem)
  have last : HasDerivAt (fun time => (trajectory time).2) (rhs (trajectory clock)).2 clock :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt clock (follows _ mem)
  apply (first.neg.prodMk last).congr_deriv
  ext <;> simp only [Function.comp_apply, reflect, field, rhs, mirror, reverseSpeed, Prod.fst_neg, Prod.snd_neg]
  ring

theorem Arrival.backward (arrival : Arrival (mirror fast) (reverseSpeed slow) eps (-bias) entry initial lo hi
    cut delay length path stop) (box : Box (mirror fast) (reverseSpeed slow) lo hi small large)
    (positive : 0 < eps) (tiny : |bias| ≤ small) (long : 0 < delay) :
    TraceSegment (field fast slow eps bias) (reflect '' arc entry stop path)
      (Central.point fast eps (-cut) (datum (mirror fast) eps entry cut stop)) (-initial, entry)
      (time (reverseSpeed slow) eps (-bias) stop path) :=
  reverse_segment (arrival.physical box positive (by rwa [abs_neg]) long)

theorem Arrival.range (arrival : Arrival curve speed eps bias entry initial lo hi cut delay length path stop) :
    ∀ state ∈ arc entry stop path, state.1 ∈ Icc cut hi := by
  rintro _ ⟨clock, mem, rfl⟩
  have range := arrival.track.bounded (Icc_subset_Icc_right arrival.inside.2.le mem)
  refine ⟨?_, range.2⟩
  rcases mem.2.eq_or_lt with rfl | before
  · exact arrival.hit.ge
  exact (arrival.before _ ⟨mem.1, before⟩).le

theorem Arrival.avoid (arrival : Arrival curve speed eps bias entry initial lo hi cut delay length path stop)
    (pos : 0 < cut) : Central.avoidsLowerRay (arc entry stop path) := by
  intro state mem zero
  exact ((pos.trans_le (arrival.range _ mem).1).ne' zero).elim

theorem Arrival.avoid_reflected (arrival : Arrival curve speed eps bias entry initial lo hi cut delay length path stop)
    (pos : 0 < cut) : Central.avoidsLowerRay (reflect '' arc entry stop path) := by
  rintro _ ⟨state, mem, rfl⟩ zero
  exact arrival.avoid pos state mem (neg_eq_zero.mp zero)

end LongestPeriod.Branch
