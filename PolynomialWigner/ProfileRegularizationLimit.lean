import PolynomialWigner.ProfileRegularizationRemoval

/-! The closed-interval physical construction has the genuine right limit
as damping tends to zero. -/
noncomputable section
open scoped Topology
open Filter Set
namespace PolynomialWigner

theorem continuousOn_damping_interval_tendsto_zero
    {V : Type*} [TopologicalSpace V] (R : ℝ→V) {u₀ : ℝ} (hu₀ : 0<u₀)
    (hR : ContinuousOn R (Icc 0 u₀)) :
    Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := by
  have hfilter : 𝓝[>] (0:ℝ)≤𝓝[Icc 0 u₀] 0 := by
    apply le_inf nhdsWithin_le_nhds
    apply Filter.le_principal_iff.mpr
    filter_upwards [eventually_mem_nhdsWithin,
      (nhdsWithin_le_nhds (gt_mem_nhds hu₀))] with t ht htu
    exact ⟨ht.le,htu.le⟩
  exact (hR 0 ⟨le_rfl,hu₀.le⟩).mono_left hfilter

end PolynomialWigner
