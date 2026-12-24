import PolynomialWigner.ActualSingleProductJets
import PolynomialWigner.RegularOutputControl
import PolynomialWigner.MicroscopicParameterGeometry

/-! Exact identification of the projected pencil trace used by the cumulant
calculus with the microscopic Stieltjes transform of the polynomial matrix. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem trace_hermitian_resolvent {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (z : ℂ) (hz : z.im≠0) :
    Matrix.trace ((H-z•1)⁻¹)=∑i,((hH.eigenvalues i:ℂ)-z)⁻¹ := by
  rw [hermitian_resolvent_spectral H hH z hz,Matrix.trace_mul_comm,
    ←Matrix.mul_assoc,unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]

theorem Pencil.distinguished_physical_trace {k d N : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hP : P.Realizes p) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀r,(X r).conjTranspose=X r) (z : ℂ) (hz : z.im≠0) :
    Matrix.trace (distinguished d*physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent z X))=
      physicalStieltjes (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues z := by
  rw [trace_distinguished_mul]
  have ht : physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent z X) 0 0=
      (N:ℂ)⁻¹*Matrix.trace ((evalMatrix p X-z•1)⁻¹) := by
    simp only [physicalBlockMean,Pencil.physicalResolvent,Matrix.trace,
      Matrix.smul_apply,Matrix.sum_apply,Matrix.diag_apply,smul_eq_mul,physicalBlocks_apply]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => (hP N X z hX hz).2 i i)
  rw [ht,trace_hermitian_resolvent _ (hp N X hX) z hz]
  rfl

namespace SingleResolventTraceData

/-- A projected microscopic trace. The separate off-real proof permits any
positive matrix dimension and either spectral half-plane. -/
def microscopic (d N : ℕ) (E σ U : ℝ) (w : ℂ)
    (hz : (spectralParameter N E σ w).im≠0) : SingleResolventTraceData d where
  z := spectralParameter N E σ w
  hz := hz
  B := distinguished d
  scale := (σ:ℂ)⁻¹
  shift := -((U/σ:ℝ):ℂ)

theorem microscopic_matrixValue {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (E σ U : ℝ) (w : ℂ) (hN : N≠0) (hσ : σ≠0)
    (hz : (spectralParameter N E σ w).im≠0) :
    (microscopic d N E σ U w hz).matrixValue P X=
      microscopicResolvent
        (rescaledParticles (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues E σ)
        (U/σ) w := by
  rw [matrixValue]
  dsimp only [microscopic]
  rw [P.distinguished_physical_trace p hp hP X hX _ hz,
    microscopic_normalization _ E σ U w hN hσ]
  simp only [Complex.ofReal_div,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  ring

end SingleResolventTraceData
end PolynomialWigner
