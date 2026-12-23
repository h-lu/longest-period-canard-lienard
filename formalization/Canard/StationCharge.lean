module

public import Canard.StationSweep

@[expose] public section
noncomputable section
open Set Filter Topology
namespace LongestPeriod
open Passage Passage.BentProbe

variable {curve speed path : ℝ → ℝ} {cut root level eps bias entry length lo hi small large clock : ℝ}

theorem Branch.Track.potential_rate (track : Branch.Track curve speed eps bias entry length lo hi path)
    (box : Branch.Box curve speed lo hi small large) (tiny : |bias| ≤ small)
    (mem : clock ∈ Icc 0 length) (cut : ℝ) :
    HasDerivAt (fun time => potential speed cut bias (path time)) (Branch.slope curve eps entry path clock) clock := by
  have diff : HasDerivAt (potential speed cut bias) (bias - speed (path clock)) (path clock) := by
    apply ((((hasDerivAt_id' (path clock)).sub_const cut).const_mul bias).sub
      (Branch.primitive_diff box.regular.continuous 0 (path clock))).congr_deriv
    ring
  apply (diff.comp clock (track.equation _ mem)).congr_deriv
  rw [Branch.velocity_eq, ← neg_sub (speed (path clock)), neg_mul_neg, mul_div_cancel₀ _
    (box.speed_pos tiny (track.bounded mem)).ne']

def Branch.Station.zone (station : Branch.Station curve speed cut root level) :=
  Icc (-station.small) station.small ×ˢ Icc station.lo station.hi

theorem Branch.Station.gauge (station : Branch.Station curve speed cut root level) :
    ∃ width size, PotentialGauge curve speed cut station.zone width size := by
  apply potential_gauge station.box.smooth station.box.regular cut (isCompact_Icc.prod isCompact_Icc)
  exact fun _ mem => (sub_neg.mpr (sub_pos.mp (station.box.speed_pos (abs_le.mpr mem.1) mem.2))).ne

namespace Passage

def clockAt (line : Branch.Sample Plane) (sign : ℝ) (test : Probe) (aligned : Bool) (clock : ℝ) :=
  clock + if aligned then offsetAt line sign test else 0

def stationPos (line : Branch.Sample Plane) (test : Probe) (aligned : Bool) (clock : ℝ) :=
  Stencil.centered (line.path test.1 clock)
    (line.path (shift 1 test) (clockAt line 1 test aligned clock))
    (line.path (shift (-1) test) (clockAt line (-1) test aligned clock))

def stationCharge (speed : ℝ → ℝ) (cut : ℝ) (line : Branch.Sample Plane) (test : Probe) (aligned : Bool) (clock : ℝ) :=
  charge speed cut (turnSample line.bias test) (stationPos line test aligned clock)

def forcing (line : Branch.Sample Plane) (test : Probe) (aligned : Bool) :=
  if aligned then 0 else alongLap line.entry test

structure StationGrid (station : Branch.Station curve speed cut root level) (line : Branch.Sample Plane)
    (test : Probe) (aligned : Bool) (start stop width radius : ℝ) : Prop where
  order : start ≤ stop
  inside : Icc start stop ⊆ Icc 0 station.length
  positive : 0 < test.1.1 ^ 3
  tiny : |line.bias test.1| ≤ station.small
  center : station.Run (test.1.1 ^ 3) (line.bias test.1) (line.entry test.1) (line.initial test.1)
    (line.path test.1) (line.stop test.1)
  shifted : ∀ sign, |sign| = 1 → |line.bias (shift sign test)| ≤ station.small ∧
    station.Run (test.1.1 ^ 3) (line.bias (shift sign test)) (line.entry (shift sign test))
      (line.initial (shift sign test)) (line.path (shift sign test)) (line.stop (shift sign test)) ∧
    MapsTo (clockAt line sign test aligned) (Icc start stop) (Icc 0 station.length)
  params : (turnSample line.bias test).Close radius radius
  positions : ∀ clock ∈ Icc start stop, (stationPos line test aligned clock).Close radius radius
  short : radius ≤ width

variable {station : Branch.Station curve speed cut root level} {line : Branch.Sample Plane} {test : Probe}
  {aligned : Bool} {start stop width size radius sign : ℝ}

namespace StationGrid
variable (grid : StationGrid station line test aligned start stop width radius)
include grid

theorem fit (mem : clock ∈ Icc start stop) : GaugeFit station.zone (turnSample line.bias test)
    (stationPos line test aligned clock) width radius radius :=
  ⟨⟨abs_le.mp grid.tiny, grid.center.track.bounded (grid.inside mem)⟩, grid.params, grid.positions _ mem, grid.short⟩

theorem side_rate (mem : clock ∈ Icc start stop) (unit : |sign| = 1) :
    HasDerivAt (fun time => potential speed cut (line.bias (shift sign test))
      (line.path (shift sign test) (clockAt line sign test aligned time)))
      (Branch.slope curve (test.1.1 ^ 3) (line.entry (shift sign test)) (line.path (shift sign test))
        (clockAt line sign test aligned clock)) clock := by
  obtain ⟨tiny, run, times⟩ := grid.shifted sign unit
  have rate := run.track.potential_rate station.box tiny (times mem) cut
  exact (rate.comp clock ((hasDerivAt_id' clock).add_const _)).congr_deriv (mul_one _)

theorem derivative (mem : clock ∈ Icc start stop) :
    HasDerivAt (stationCharge speed cut line test aligned)
      ((((stationPos line test aligned clock).map curve).total - forcing line test aligned) / test.1.1 ^ 3) clock := by
  have center := grid.center.track.potential_rate station.box grid.tiny (grid.inside mem) cut
  apply (((grid.side_rate mem abs_one).fun_sub center).fun_add
    ((grid.side_rate mem (sign := -1) (by norm_num)).fun_sub center)).congr_deriv
  simp only [Branch.slope, Branch.gap, Stencil.map, stationPos, Stencil.centered, Stencil.total, forcing,
    alongLap, secondStep, difference, shift, clockAt, offsetAt, Prod.mk.eta]
  cases aligned <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

end StationGrid
end Passage
end LongestPeriod
