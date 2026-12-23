module

public import Canard.Station

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod.Branch

variable {curve speed path other : ℝ → ℝ} {eps bias entry length lo hi small large clock origin : ℝ}

theorem Track.shift {span : ℝ} (track : Track curve speed eps bias entry length lo hi path)
    (start : 0 ≤ origin) (long : 0 ≤ span) (short : origin + span ≤ length) :
    Track curve speed eps bias (entry - origin) span lo hi (fun time => path (time + origin)) := by
  have inside (time : ℝ) (mem : time ∈ Icc 0 span) : time + origin ∈ Icc 0 length :=
    ⟨add_nonneg mem.1 start, by linarith [mem.2]⟩
  refine ⟨long, by linarith [track.floor], by linarith [track.ceiling], fun _ mem => track.bounded (inside _ mem), ?_⟩
  intro time mem
  have diff := (track.equation _ (inside _ mem)).comp time ((hasDerivAt_id' time).add_const origin)
  apply diff.congr_deriv
  simp only [velocity, mul_one]
  ring

theorem Track.travel (track : Track curve speed eps bias entry length lo hi path)
    (box : Box curve speed lo hi small large) (positive : 0 < eps) (tiny : |bias| ≤ small)
    (start : origin ∈ Icc 0 length) (last : clock ∈ Icc 0 length) :
    |path clock - path origin| ≤ (curve hi - curve lo) / small / eps * |clock - origin| := by
  apply (convex_Icc (0 : ℝ) length).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun _ mem => (track.equation _ mem).differentiableAt) _ start last
  intro time mem
  rw [(track.equation _ mem).deriv, Real.norm_eq_abs, velocity_eq, slope, abs_neg, abs_div, abs_div,
    abs_of_pos positive, abs_of_pos (box.speed_pos tiny (track.bounded mem)), div_div, div_div, mul_comm small]
  have bound := track.gap_bound box.toStrip mem
  exact div_le_div₀ ((abs_nonneg _).trans bound) bound (mul_pos positive box.positive)
    (mul_le_mul_of_nonneg_left (box.rates _ tiny _ (track.bounded mem)).1 positive.le)

variable {cut root level target next initial second stop finish layer : ℝ}
  {station : Station curve speed cut root level}

def Station.span (station : Station curve speed cut root level) := curve station.hi - curve station.lo

def Station.wide (station : Station curve speed cut root level) (startError entryError biasError : ℝ) :=
  response station.small station.large station.span 1 0 startError entryError biasError

def Station.late (station : Station curve speed cut root level) (eps layer wide entryError biasError : ℝ) :=
  response station.small station.large station.span eps layer
    (wide + station.span / station.small / eps * entryError) 0 biasError

structure Aligned (station : Station curve speed cut root level) (eps layer bias target entry next initial second : ℝ)
    (path other : ℝ → ℝ) (stop finish : ℝ) : Prop where
  pos : 0 < eps
  width : 0 < layer
  short : 2 * layer ≤ station.delay
  tiny : |bias| ≤ station.small
  near : |target| ≤ station.small
  first : station.Run eps bias entry initial path stop
  last : station.Run eps target next second other finish
  close : |next - entry| ≤ layer
  room : stop + (next - entry) ≤ station.length
  down : Descends curve speed station.lo station.hi station.small station.large (station.delay / 2) eps

namespace Aligned
variable (pair : Aligned station eps layer bias target entry next initial second path other stop finish)
include pair

theorem wide_bound (mem : clock ∈ Icc 0 station.length) :
    |path clock - other clock| ≤ station.wide |second - initial| |next - entry| |target - bias| := by
  have bound := pair.first.track.stability pair.last.track station.box pair.pos pair.tiny pair.near mem
  rw [pair.first.start, pair.last.start, abs_sub_comm initial, abs_sub_comm entry, abs_sub_comm bias] at bound
  apply (bound.trans (response_mono pair.pos station.box.positive station.box.large_pos (abs_nonneg _) mem.1)).trans_eq
  simp [response, Station.wide, Station.span]

theorem range : 2 * layer ≤ stop ∧ stop ≤ station.length ∧ station.delay / 2 ≤ stop + (next - entry) := by
  have bound := (abs_le.mp pair.close).1
  exact ⟨pair.short.trans pair.first.inside.1.le, pair.first.inside.2.le,
    by linarith [pair.short, pair.first.inside.1]⟩

theorem late_bound (mem : clock ∈ Icc (2 * layer) stop) :
    |path clock - other (clock + (next - entry))| ≤ station.late eps layer
      (station.wide |second - initial| |next - entry| |target - bias|) |next - entry| |target - bias| := by
  have long : layer ≤ clock - layer := by linarith [mem.1]
  have size := pair.width.le.trans long
  have starts : 0 ≤ layer + (next - entry) := by linarith [(abs_le.mp pair.close).1]
  have ends := mem.2.trans pair.range.2.1
  have left := pair.first.track.shift pair.width.le size (by linarith)
  have right := pair.last.track.shift starts size (by linarith [mem.2, pair.room])
  have bound := left.stability right station.box pair.pos pair.tiny pair.near (right_mem_Icc.mpr size)
  simp only [sub_add_cancel, show clock - layer + (layer + (next - entry)) = clock + (next - entry) by ring,
    zero_add, show next - (layer + (next - entry)) = entry - layer by ring, sub_self, abs_zero, abs_sub_comm bias] at bound
  have here : layer ∈ Icc 0 station.length := ⟨pair.width.le, by linarith⟩
  have there : layer + (next - entry) ∈ Icc 0 station.length := ⟨starts, by linarith [mem.2, pair.room]⟩
  have travel := pair.last.track.travel station.box pair.pos pair.near here there
  rw [add_sub_cancel_left, abs_sub_comm (other _)] at travel
  have error := (abs_sub_le (path layer) (other layer) _).trans (add_le_add (pair.wide_bound here) travel)
  apply (bound.trans (response_mono pair.pos station.box.positive station.box.large_pos (abs_nonneg _) long)).trans
  exact div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left error station.box.large_pos.le) (Real.exp_pos _).le) _) station.box.positive.le

theorem stop_bound : |finish - (stop + (next - entry))| ≤ station.late eps layer
      (station.wide |second - initial| |next - entry| |target - bias|) |next - entry| |target - bias| /
        moves station.small station.large := by
  have half := half_pos station.window.long
  have sub := Icc_subset_Icc_left (b := station.length) half.le
  have bound := descent_bound (func := other) (fun _ mem => (pair.last.track.equation _ (sub mem)).differentiableAt)
    (step := moves station.small station.large) (fun time mem => by
      rw [(pair.last.track.equation _ (sub mem)).deriv]
      exact pair.down _ pair.near _ _ _ pair.last.track time mem)
    (start := finish) (stop := stop + (next - entry)) ⟨by linarith [pair.last.inside.1], pair.last.inside.2.le⟩
    ⟨pair.range.2.2, pair.room⟩
  rw [pair.last.hit.trans pair.first.hit.symm] at bound
  rw [le_div_iff₀' station.box.moves_pos]
  exact bound.trans (pair.late_bound (right_mem_Icc.mpr pair.range.1))

end Aligned
end LongestPeriod.Branch
