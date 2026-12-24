import PolynomialWigner.ActualNonregularBound
import PolynomialWigner.RegularOutputControl

/-! Controlling the missing output coordinate by the actual one-resolvent law. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entire internal mean of a regular two-resolvent word is controlled
by its regular scalar coordinates and the ordinary averaged one-resolvent
estimate. The missing distinguished coordinate is derived analytically. -/
theorem actual_regular_mean_bound {k d : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (D : DysonData P)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b) (hHol : UpperHolomorphic D)
    (B : InternalMatrix d) (hB : Matrix.trace (b.P*B) = 0) :
    ∃ η₀ C : ℝ, 0 < η₀ ∧ 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∀ X : Fin k → Matrix (Fin N) (Fin N) ℂ, (∀ j, (X j).conjTranspose = X j) →
      ∀ η Δ Z : ℝ, 0 < η → η < η₀ → 0 ≤ Δ → 0 ≤ Z →
      (∀ w : ℂ, ‖w-(E:ℂ)‖ < 2*η → η/2 ≤ |w.im| →
        ‖Matrix.trace (B*(physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent w X)-D.M w))‖ ≤
          Δ/((N:ℝ)*|w.im|)) →
      ∀ s t : Bool,
        (∀ i j, ‖Matrix.trace (regularCoordinate b.P 0 i j*physicalBlockMean (N:ℂ)⁻¹
          (P.physicalTwoResolvent (signedSpectralPoint E η s) (signedSpectralPoint E η t) X B))‖ ≤ Z) →
        ‖physicalBlockMean (N:ℂ)⁻¹
          (P.physicalTwoResolvent (signedSpectralPoint E η s) (signedSpectralPoint E η t) X B)‖ ≤
            (d+1 : ℕ)*(Z+(‖b.P‖/‖b.P 0 0‖)*(C+4*Δ/((N:ℝ)*η^2))) := by
  obtain ⟨η₀,C,hη₀,hC,hbound⟩ := actual_nonregular_coordinate_bound P p hP D E b hR hHol B hB
  refine ⟨η₀,C,hη₀,hC,?_⟩
  intro N hN X hX η Δ Z hη hηsmall hΔ hZ herr s t hreg
  exact norm_internalMatrix_le_regular_coordinates b.P _ Z _ hZ (by positivity) hreg
    (hbound N hN X hX η Δ hη hηsmall hΔ herr s t)

end PolynomialWigner
