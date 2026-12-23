module

public import Canard.TransitionFamily

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace LongestPeriod.Competitor

def Sample.distance (fast : ℝ → ℝ) (fold height : ℝ) (sample : Sample) :=
  separation fast fold height sample.bias sample.trace

def nearby (fast slow : ℝ → ℝ) (fold height lower upper : ℝ) :=
  (comap Sample.eps (𝓝[>] (0 : ℝ)) ⊓ comap (Sample.distance fast fold height) (𝓝 0)) ⊓
    𝓟 {sample | Valid fast slow lower upper sample}

variable {fast slow : ℝ → ℝ} {fold height lower upper : ℝ} {along : Filter Sample}
  {property : ℝ → ℝ → Set Plane → ℝ → Prop}

theorem nearby_cluster (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    Cluster (nearby fast slow fold height lower upper) fast slow fold height lower upper 0 fold (right fast height) height := by
  have family : Family (nearby fast slow fold height lower upper) fast slow fold height lower upper :=
    ⟨shape, control, tendsto_comap.mono_left (inf_le_left.trans inf_le_left),
      eventually_inf_principal.mpr (.of_forall fun _ valid => valid)⟩
  have near : Tendsto (Sample.distance fast fold height) (nearby fast slow fold height lower upper) (𝓝 0) :=
    tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
  apply family.transition
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => le_max_left _ _) near
  exact squeeze_zero (fun _ => hausdorffDist_nonneg) (fun _ => le_max_right _ _) near

theorem nearby_uniform {claim : Sample → Prop}
    (holds : ∀ᶠ sample in nearby fast slow fold height lower upper, claim sample) :
    ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ sample, Valid fast slow lower upper sample → sample.eps = eps →
      sample.distance fast fold height < radius → claim sample := by
  have basis := (((nhdsGT_basis (0 : ℝ)).comap Sample.eps).inf
    ((nhds_basis_ball (x := (0 : ℝ))).comap (Sample.distance fast fold height))).inf_principal
    {sample | Valid fast slow lower upper sample}
  obtain ⟨⟨width, radius⟩, ⟨wide, positive⟩, ready⟩ := basis.eventually_iff.mp holds
  refine ⟨radius, positive, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT wide] with eps tiny sample ok eq close
  apply ready
  refine ⟨⟨by rw [mem_preimage, eq]; exact tiny, ?_⟩, ok⟩
  have nonneg : 0 ≤ sample.distance fast fold height := le_max_of_le_left (abs_nonneg _)
  simpa only [mem_preimage, mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg nonneg] using close

theorem fixed_neighborhood (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (holds : ∀ᶠ sample in nearby fast slow fold height lower upper,
      property sample.eps sample.bias sample.trace sample.duration) :
    ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → separation fast fold height bias trace < radius →
      property eps bias trace duration := by
  obtain ⟨radius, pos, ready⟩ := nearby_uniform holds
  refine ⟨radius, pos, ?_⟩
  filter_upwards [ready, self_mem_nhdsWithin] with eps all positive bias member trace duration cycle close
  obtain ⟨sample, valid, rfl, rfl, rfl, rfl⟩ := sample_exists shape control positive member cycle
  exact all sample valid rfl close

theorem bias_window (shape : H1 fast fold height) (control : H2 slow fold lower upper) :
    ∃ scale > 0, ∃ radius > 0, ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → separation fast fold height bias trace < radius →
      |bias| < scale * eps := by
  obtain ⟨scale, large, captured⟩ := captures shape control
  exact ⟨scale, large, fixed_neighborhood (property := fun eps bias _ _ => |bias| < scale * eps)
    shape control (captured (nearby_cluster shape control))⟩

theorem localizes (shape : H1 fast fold height) (control : H2 slow fold lower upper)
    (gaps : Gaps fast slow fold height lower) {periods : ℝ → ℝ}
    (leading : Tendsto (fun eps => eps * periods eps) (𝓝[>] (0 : ℝ)) (𝓝 (slowTime fast slow fold height)))
    (holds : ∀ᶠ sample in nearby fast slow fold height lower upper,
      property sample.eps sample.bias sample.trace sample.duration) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ bias ∈ Icc lower upper, ∀ trace duration,
      Cycle (field fast slow eps bias) trace duration → periods eps ≤ duration → property eps bias trace duration := by
  obtain ⟨radius, positive, ready⟩ := fixed_neighborhood shape control holds
  obtain ⟨gap, large, excluded⟩ := period_gap_radius shape control gaps positive
  filter_upwards [self_mem_nhdsWithin, ready, excluded, leading.eventually_const_lt (sub_lt_self _ large)]
    with eps (pos : 0 < eps) all short high bias member trace duration cycle long
  apply all bias member _ _ cycle
  exact lt_of_not_ge fun outside => (high.trans_le (mul_le_mul_of_nonneg_left long pos.le)).not_ge
    (short bias member _ _ cycle outside)

end LongestPeriod.Competitor
