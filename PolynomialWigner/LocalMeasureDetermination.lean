import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Compactness.Lindelof

/-! Local determination of finite measures by compact continuous test functions.
Urysohn cutoffs first compare compact sets inside the open testing domain;
outer and inner regularity then recover the entire restricted measure. -/
noncomputable section
open scoped Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner

/-- A compact set inside an open real set admits a compactly supported continuous
cutoff whose full topological support stays inside that open set. -/
theorem exists_compact_cutoff_in_open {K U : Set ℝ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : C_c(ℝ, ℝ), tsupport f ⊆ U ∧ EqOn f 1 K ∧
      ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨C, hC, hCc, hKC, hCU⟩ := exists_compact_closed_between hK hU hKU
  have hcl : IsCompact (closure (interior C)) := hC.of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset hCc)
  obtain ⟨f, hf, hfone, hfrange⟩ := exists_tsupport_one_of_isOpen_isClosed
    isOpen_interior hcl hK.isClosed hKC
  have hfs : tsupport f ⊆ C := hf.trans interior_subset
  have hfc : HasCompactSupport f := hC.of_isClosed_subset (isClosed_tsupport f) hfs
  exact ⟨⟨f, hfc⟩, hfs.trans hCU, hfone, hfrange⟩

/-- Local compact-test equality implies the compact-set comparison needed for
measure determination. -/
theorem measure_compact_le_of_local_test_eq (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ f : C_c(ℝ, ℝ), tsupport f ⊆ U →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν)
    {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ U) : μ K ≤ ν K := by
  rw [K.measure_eq_iInf_isOpen ν]
  refine le_iInf fun V => le_iInf fun hKV => le_iInf fun hV => ?_
  obtain ⟨f, hf, hfone, hfrange⟩ := exists_compact_cutoff_in_open hK
    (hV.inter hU) (subset_inter hKV hKU)
  have hfi : Integrable (fun x => f x) μ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  calc
    μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) := hfi.measure_le_integral
      (Filter.Eventually.of_forall fun x => (hfrange x).1)
      (fun x hx => (hfone hx).ge)
    _ = ENNReal.ofReal (∫ x, f x ∂ν) := congrArg ENNReal.ofReal (h f (hf.trans inter_subset_right))
    _ ≤ ν V := integral_le_measure (fun x _ => (hfrange x).2) (fun x hx => by
      have hn : x ∉ tsupport f := fun hxf => hx (hf hxf).1
      have hzero : f x = 0 := by
        by_contra hfx
        exact hn (subset_tsupport f hfx)
      exact hzero.le)

/-- Finite real measures agreeing on all compactly supported continuous tests
inside an open set have equal restrictions to that set. -/
theorem restrict_eq_of_local_test_integrals (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ f : C_c(ℝ, ℝ), tsupport f ⊆ U →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ.restrict U = ν.restrict U := by
  have hcompact (K : Set ℝ) (hK : IsCompact K) (hKU : K ⊆ U) : μ K = ν K :=
    le_antisymm (measure_compact_le_of_local_test_eq μ ν hU h hK hKU)
      (measure_compact_le_of_local_test_eq ν μ hU (fun f hf => (h f hf).symm) hK hKU)
  apply Measure.ext
  intro A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    (hA.inter hU.measurableSet).measure_eq_iSup_isCompact μ,
    (hA.inter hU.measurableSet).measure_eq_iSup_isCompact ν]
  apply iSup_congr
  intro K
  apply iSup_congr
  intro hKA
  apply iSup_congr
  intro hK
  exact hcompact K hK (hKA.trans inter_subset_right)

/-- Equality of measure restrictions is local on the real line. A countable
neighborhood subcover patches the local equalities without a finiteness
assumption on either measure. -/
theorem restrict_eq_of_locally_restrict_eq (μ ν : Measure ℝ) (U : Set ℝ)
    (h : ∀ x ∈ U, ∃ V : Set ℝ, V ∈ 𝓝 x ∧ μ.restrict V = ν.restrict V) :
    μ.restrict U = ν.restrict U := by
  classical
  choose V hV hEq using h
  have hL : IsLindelof U := IsLindelof.of_coe
  obtain ⟨s, hs, hcover⟩ := hL.elim_nhds_subcover' V hV
  apply Measure.restrict_congr_mono hcover
  exact (Measure.restrict_biUnion_congr hs).mpr (fun x _ => hEq x x.property)

end PolynomialWigner
