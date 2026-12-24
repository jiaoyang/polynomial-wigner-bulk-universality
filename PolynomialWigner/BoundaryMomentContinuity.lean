import PolynomialWigner.BoundaryMomentData
import PolynomialWigner.RegularBoundaryTraceBounds

/-! The boundary O(eta) error needed in the actual averaged moment event. -/
noncomputable section
open scoped BigOperators Topology
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The full internal operator norm approaches either actual boundary branch
at order eta. Scalar analyticity is applied only to finitely many entries. -/
theorem regular_boundary_matrix_vertical_bound {k d : ℕ} (P : Pencil k d) (D : DysonData P)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b) (hHol : UpperHolomorphic D) :
    ∃ η₀ C : ℝ, 0 < η₀ ∧ 0 < C ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ s : Bool,
      ‖D.M (schurSignedParameter E η s)-boundarySign b s‖ ≤ C*η := by
  classical
  let ι := Fin (d+1) × Fin (d+1)
  have hs (i : ι) := regular_boundary_trace_vertical_bounds D E b hR hHol
    (Matrix.stdBasisMatrix i.2 i.1 1)
  choose r c hr hc hbounds using hs
  let η₀ := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty) r
  let C₀ := ∑ i : ι, c i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => (hc i).le)
  refine ⟨η₀,(d+1 : ℝ)*(1+C₀),?_,by positivity,?_⟩
  · exact (Finset.lt_inf'_iff _).mpr (fun i _ => hr i)
  · intro η hη hηsmall s
    have hentry (i j : Fin (d+1)) :
        ‖(D.M (schurSignedParameter E η s)-boundarySign b s) i j‖ ≤ C₀*η := by
      have hsmall : η < r (i,j) := hηsmall.trans_le (Finset.inf'_le _ (Finset.mem_univ (i,j)))
      have hh := hbounds (i,j) η hη hsmall
      have hci : c (i,j) ≤ C₀ := Finset.single_le_sum (fun l _ => (hc l).le) (Finset.mem_univ (i,j))
      have hle : c (i,j)*η ≤ C₀*η := mul_le_mul_of_nonneg_right hci hη.le
      cases s with
      | false =>
        have hx := hh.1.2.1
        simp only [trace_stdBasisMatrix_mul] at hx
        exact hx.trans hle
      | true =>
        have hx := hh.2.2.1
        simp only [trace_stdBasisMatrix_mul] at hx
        simpa only [schurSignedParameter,boundarySign,ite_true,Complex.ofReal_neg,neg_mul,
          ←sub_eq_add_neg,Matrix.sub_apply] using hx.trans hle
    apply matrix_opNorm_le_row_sum _ _ (by positivity)
    intro i
    calc
      _ ≤ ∑ _j : Fin (d+1), C₀*η := Finset.sum_le_sum (fun j _ => hentry i j)
      _ = (d+1 : ℝ)*C₀*η := by simp; ring
      _ ≤ _ := by gcongr; linarith

/-- Combining the ordinary averaged local law with the deterministic
boundary continuation gives the error used in the actual Dyson source. -/
theorem averaged_boundary_error {k d N : ℕ} (P : Pencil k d) (D : DysonData P)
    (E : ℝ) (b : BoundaryData d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (η τ C : ℝ) (s : Bool)
    (hlocal : ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalResolvent (schurSignedParameter E η s) X)-
      D.M (schurSignedParameter E η s)‖ ≤ τ)
    (hboundary : ‖D.M (schurSignedParameter E η s)-boundarySign b s‖ ≤ C*η) :
    ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalResolvent (schurSignedParameter E η s) X)-
      boundarySign b s‖ ≤ τ+C*η := by
  calc
    _ = ‖(physicalBlockMean (N : ℂ)⁻¹ (P.physicalResolvent (schurSignedParameter E η s) X)-
        D.M (schurSignedParameter E η s))+(D.M (schurSignedParameter E η s)-boundarySign b s)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hlocal hboundary)

end PolynomialWigner
