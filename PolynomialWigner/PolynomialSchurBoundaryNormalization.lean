import PolynomialWigner.PolynomialSchurHierarchy
import PolynomialWigner.FockBoundaryDensity

/-! The scale in the regular-energy theorem equals the article's scalar
spectral-density normalization for every polynomial Schur linearization. -/
noncomputable section
open scoped Topology
open Filter MeasureTheory
namespace PolynomialWigner
namespace Pencil.PolynomialSchurRealization
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)

theorem sigma_eq_fockSpectralDensity (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (S.fockSchurRealization hp).dysonData E b) :
    b.sigma=Real.pi*fockSpectralDensity p hp E := by
  let F := S.fockSchurRealization hp
  have hst (z : ℂ) (hz : 0 < z.im) :
      F.dysonData.M z 0 0=∫x,((x:ℂ)-z)⁻¹ ∂(fockSpectralLaw p hp:Measure ℝ) := by
    change F.M z 0 0=_
    rw [F.physical_entry]
    exact fockSpectralLaw_stieltjes p hp z hz.ne'
  have he := stieltjesBoundaryDensity_eq_of_matrix_limit F.dysonData
    (fockSpectralLaw p hp:Measure ℝ) hst E hreg.2.2
  have hu : (b.U 0 0).im=0 := by
    have hh := (show b.U.IsHermitian from b.hermitianU).coe_re_apply_self 0
    simpa only [Complex.ofReal_im] using (congrArg Complex.im hh).symm
  have hb : (b.plus 0 0).im=b.sigma := by
    simp [BoundaryData.plus,BoundaryData.sigma,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hu]
  change fockSpectralDensity p hp E=(b.plus 0 0).im/Real.pi at he
  rw [he,hb]
  exact (mul_div_cancel₀ b.sigma Real.pi_ne_zero).symm

end Pencil.PolynomialSchurRealization
end PolynomialWigner
