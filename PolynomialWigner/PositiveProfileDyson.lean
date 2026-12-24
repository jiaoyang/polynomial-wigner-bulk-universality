import PolynomialWigner.UniformProfileHomotopy
import PolynomialWigner.ProfileDysonPositivity
import PolynomialWigner.PositiveMatrixPath
import PolynomialWigner.PhysicalBoundaryData

/-! The small diagonal-profile correction is on the positive physical branch.
This follows from the genuine variance homotopy and its Ward identity. -/
noncomputable section
open scoped BigOperators Topology ComplexOrder Matrix
open Set Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

lemma Pencil.profileDyson_homotopy_posDef (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (hv : ∀r i,0≤v r i)
    (A M : InternalMatrix d) (hA : (-hermitianImag A).PosDef)
    (hM : (hermitianImag M).PosDef)
    (R : ℝ→Fin (N+1)→InternalMatrix d)
    (hc : ContinuousOn R (Icc 0 1)) (h0 : R 0=(fun _=>M))
    (hR : ∀t∈Icc 0 1,∀i,(A-L.profileVariance (varianceProfilePath v t) (R t) i)*R t i=1) :
    ∀t∈Icc 0 1,∀i,(hermitianImag (R t i)).PosDef := by
  apply posDef_continuous_family_path (fun t i=>hermitianImag (R t i))
  · intro i
    exact continuous_hermitianImag.comp_continuousOn ((continuous_apply i).comp_continuousOn hc)
  · intro t _ i
    exact hermitianImag_hermitian _
  · intro i
    simpa only [h0] using hM
  · intro t ht hpos i
    exact L.profileDyson_imaginary_posDef (varianceProfilePath v t)
      (varianceProfilePath_nonneg v hv ht) A hA (R t)
      (fun i=>Matrix.mul_eq_one_comm.mp (hR t ht i)) hpos i

/-- For positive imaginary spectral data, the constructed nearby profile
solution has strictly positive imaginary part, with a uniform true inverse
of its nonlinear stability operator. -/
theorem WignerInput.eventually_exists_positive_stable_profileDyson
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (L : Pencil k d) (C m : ℝ) (hC : 0≤C) (hm : 0≤m) :
    ∃K : ℝ,0≤K ∧ ∀ᶠN : ℕ in atTop,∀A M : InternalMatrix d,
      (A-L.variance M)*M=1 → ‖M‖≤m → StableWithBound (L.stability M M) C →
      (-hermitianImag A).PosDef → (hermitianImag M).PosDef →
      ∃R : Fin (N+1)→InternalMatrix d,
        ‖R-(fun _=>M)‖≤K/((N+1:ℕ):ℝ) ∧
        (∀i,(hermitianImag (R i)).PosDef) ∧
        (∀i,(R i).det≠0) ∧
        (∀i,(R i)⁻¹=A-L.profileVariance (W.diagonalVarianceProfile (N+1)) R i) ∧
        ∃Q:(Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R (Q H)=H) ∧
          (∀H,‖Q H‖≤(4*(2+C))*‖H‖) := by
  obtain ⟨K,hK,hsol⟩ := W.eventually_exists_profileDyson_homotopy L C m hC hm
  refine ⟨K,hK,?_⟩
  filter_upwards [hsol] with N hN
  intro A M hM hMb hStable hA hP
  obtain ⟨R,hc,h0,hnear,hR,hQ⟩ := hN A M hM hMb hStable
  have h1 : (1:ℝ)∈Icc 0 1 := by constructor <;> norm_num
  have hpos := L.profileDyson_homotopy_posDef (W.diagonalVarianceProfile (N+1))
    (W.diagonalVarianceProfile_nonneg (N+1)) A M hA hP R hc h0 hR 1 h1
  have heq (i : Fin (N+1)) :
      (A-L.profileVariance (W.diagonalVarianceProfile (N+1)) (R 1) i)*R 1 i=1 := by
    simpa only [varianceProfilePath_one] using hR 1 h1 i
  exact ⟨R 1,hnear 1 h1,hpos,(fun i=>Matrix.det_ne_zero_of_left_inverse (heq i)),
    (fun i=>Matrix.inv_eq_left_inv (heq i)),hQ⟩

end PolynomialWigner
