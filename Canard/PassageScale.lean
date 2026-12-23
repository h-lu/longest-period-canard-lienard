module

public import Canard.FlowWindow
public import Canard.FoldTaylor
public import Canard.Cubic
public import Canard.Equator
public import Canard.AttractingBranch

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace LongestPeriod.Passage

abbrev Parameters := ℝ × ℝ × ℝ × ℝ

def inner (delta bias : ℝ) : Parameters := (delta, bias, 0, 1)

def moving (width bias rate : ℝ) : Parameters := (width, bias, -1, rate)

def speed (slow : ℝ → ℝ) (fold : ℝ) (data : Parameters) (coord : ℝ) :=
  data.2.1 - slow (fold + data.1 * coord)

def numerator (fast : ℝ → ℝ) (fold : ℝ) (data : Parameters) (clock coord : ℝ) :=
  data.2.2.1 + data.2.2.2 * clock + coord ^ 2 * phi fast fold (data.1 * coord)

def slope (fast slow : ℝ → ℝ) (fold : ℝ) (data : Parameters) (clock coord : ℝ) :=
  numerator fast fold data clock coord / speed slow fold data coord

def EquationOn (fast slow : ℝ → ℝ) (fold : ℝ) (data : Parameters)
    (path : ℝ → ℝ) (window : Set ℝ) : Prop :=
  ∀ clock ∈ window, HasDerivAt path (slope fast slow fold data clock (path clock)) clock

def rhs (fast slow : ℝ → ℝ) (fold : ℝ) (input : Parameters × Plane) : Plane :=
  (1, slope fast slow fold input.1 input.2.1 input.2.2)

def domain (slow : ℝ → ℝ) (fold : ℝ) : Set (Parameters × Plane) :=
  {input | 0 < speed slow fold input.1 input.2.2}

def graph (path : ℝ → ℝ) (clock : ℝ) : Plane := (clock, path clock)

variable {fast slow path : ℝ → ℝ} {fold height lower upper start stop : ℝ} {data : Parameters}
  {window : Set ℝ}

theorem domain_open (control : H2 slow fold lower upper) : IsOpen (domain slow fold) := by
  have cont := control.smooth.continuous
  apply isOpen_lt continuous_const
  unfold speed
  fun_prop

theorem rhs_smooth (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ContDiffOn ℝ ∞ (rhs fast slow fold) (domain slow fold) := by
  have first := shape.phi_smooth
  have second := control.smooth
  refine contDiffOn_const.prodMk (ContDiffOn.fun_div ?_ ?_ ?_)
  · unfold numerator
    fun_prop
  · unfold speed
    fun_prop
  · exact fun input member => (show 0 < speed slow fold input.1 input.2.2 from member).ne'

theorem EquationOn.follows (eq : EquationOn fast slow fold data path window) :
    Follows (fun state => rhs fast slow fold (data, state)) (graph path) window :=
  fun time member => (hasDerivAt_id' time).prodMk (eq time member)

theorem zero_width (shape : H1 fast fold height) (units : Normalized fast slow fold)
    (offset rate clock coord : ℝ) :
    slope fast slow fold (0, 0, offset, rate) clock coord = offset + rate * clock + coord ^ 2 / 2 := by
  simp [slope, numerator, speed, shape.phi_zero units, units.2]
  ring

theorem zero_speed (units : Normalized fast slow fold) (offset rate coord : ℝ) :
    speed slow fold (0, 0, offset, rate) coord = 1 := by simp [speed, units.2]

theorem cubic_phi (offset : ℝ) : phi cubic (-1) offset = 1 / 2 - offset / 3 := by
  by_cases zero : offset = 0
  · simp [zero, cubic_shape.phi_zero vdp_units]
  rw [cubic_shape.phi_formula zero, show -1 + offset = offset - 1 by ring, cubic_drop,
    div_eq_iff (pow_ne_zero 2 zero)]
  ring

theorem vdp_inner (delta bias clock coord : ℝ) : slope cubic id (-1) (inner delta bias) clock coord =
    (clock + coord ^ 2 / 2 - delta * coord ^ 3 / 3) / (1 + bias - delta * coord) := by
  simp only [slope, numerator, speed, inner, id_eq, cubic_phi]
  congr 1 <;> ring

theorem vdp_moving (width bias rate clock coord : ℝ) : slope cubic id (-1) (moving width bias rate) clock coord =
    (-1 + rate * clock + coord ^ 2 / 2 - width * coord ^ 3 / 3) / (1 + bias - width * coord) := by
  simp only [slope, numerator, speed, moving, id_eq, cubic_phi]
  congr 1 <;> ring

variable {Index : Type*} {along : Filter Index} {params : Index → Parameters}
  {paths : Index → ℝ → ℝ} {delta bias width rate : Index → ℝ}

theorem uniform_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (before : start < 0) (after : 0 < stop)
    (positive : ∀ clock ∈ Icc start stop, 0 < speed slow fold data (path clock))
    (eq : EquationOn fast slow fold data path (Icc start stop))
    (parameters : Tendsto params along (𝓝 data))
    (initial : Tendsto (fun idx => paths idx 0) along (𝓝 (path 0)))
    (solutions : ∀ᶠ idx in along, EquationOn fast slow fold (params idx) (paths idx) (Ioo start stop)) :
    TendstoUniformlyOn paths path along (Ioo start stop) := by
  have convergence := window_convergence (paths := fun idx => graph (paths idx)) (param := data)
    (reference := graph path) (params := params) before after
    (domain_open control) (rhs_smooth shape control) positive eq.follows parameters
    (tendsto_const_nhds.prodMk_nhds initial) (solutions.mono fun _ solution => solution.follows)
  refine tendstoUniformlyOn_iff.mpr fun tolerance small => ?_
  filter_upwards [tendstoUniformlyOn_iff.mp convergence tolerance small] with idx close
  intro time member
  have bound := close time member
  rw [Prod.dist_eq] at bound
  exact (lt_of_le_of_lt (le_max_right _ _) bound)

theorem moving_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (before : start < 0) (after : 0 < stop)
    (widthSmall : Tendsto width along (𝓝 0)) (biasSmall : Tendsto bias along (𝓝 0))
    (rateSmall : Tendsto rate along (𝓝 0)) (crosses : ∀ᶠ idx in along, paths idx 0 = 0)
    (solutions : ∀ᶠ idx in along, EquationOn fast slow fold (moving (width idx) (bias idx) (rate idx))
      (paths idx) (Ioo start stop)) :
    TendstoUniformlyOn paths Equator.crossing along (Ioo start stop) := by
  refine uniform_limit (data := moving 0 0 0) (params := fun idx => moving (width idx) (bias idx) (rate idx))
    shape control before after ?_ ?_ ?_ ?_ solutions
  · intro time _
    rw [moving, zero_speed units]
    exact one_pos
  · intro clock _
    rw [moving, zero_width shape units, zero_mul, add_zero]
    exact Equator.crossing_equation clock
  · exact widthSmall.prodMk_nhds (biasSmall.prodMk_nhds (tendsto_const_nhds.prodMk_nhds rateSmall))
  · rw [Equator.crossing_zero]
    exact tendsto_const_nhds.congr' (crosses.mono fun _ equal => equal.symm)

theorem inner_limit (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (units : Normalized fast slow fold) (before : start < 0) (after : 0 < stop) (safe : stop < Airy.airyPole)
    (small : Tendsto delta along (𝓝 0)) (biasSmall : Tendsto bias along (𝓝 0))
    (initial : Tendsto (fun idx => paths idx 0) along (𝓝 (Airy.airyX 0)))
    (solutions : ∀ᶠ idx in along, EquationOn fast slow fold (inner (delta idx) (bias idx))
      (paths idx) (Ioo start stop)) :
    TendstoUniformlyOn paths Airy.airyX along (Ioo start stop) := by
  refine uniform_limit (data := inner 0 0) (params := fun idx => inner (delta idx) (bias idx))
    shape control before after ?_ ?_ ?_ initial solutions
  · intro time _
    rw [inner, zero_speed units]
    exact one_pos
  · intro clock member
    rw [inner, zero_width shape units, one_mul, zero_add]
    exact Airy.attracting_branch.2.1 clock (member.2.trans_lt safe)
  · exact small.prodMk_nhds (biasSmall.prodMk_nhds tendsto_const_nhds)

end LongestPeriod.Passage
