import PolynomialWigner.PolynomialSchurFock
import PolynomialWigner.AffinePolynomialInverse
import PolynomialWigner.FiniteRegularity
import PolynomialWigner.FockSpectralLaw

/-! Proposition 2.5 for every fixed polynomial Schur linearization. The
physical auxiliary limit and its nilpotency are conclusions derived from the
literal polynomial inverse; no minimality assumption is present. -/
noncomputable section
open scoped BigOperators Topology ComplexOrder
open Filter MeasureTheory
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1200000
namespace Pencil.PolynomialSchurRealization
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p)

theorem fock_limit_jointlyNilpotent (hp : SelfAdjointPolynomial p) :
    ∃n:ℕ,JointlyNilpotentAt (fun r=>(S.fockSchurRealization hp).limit*L.K r) n := by
  let Q := (Fock.expectation (k:=k)).toLinearMap.mapMatrix
    (evalAlgebraMatrix S.inversePolynomial Fock.semicircular)
  let K := L.schurIndexedCoefficient
  obtain ⟨n,hn⟩ := affine_polynomial_inverse_averaged_jointlyNilpotent
    L.schurAuxiliaryConstant L.schurAuxiliaryCoefficient S.inversePolynomial
    S.auxiliary_mul_inverse S.inverse_mul_auxiliary Fock.semicircular
    (Fock.expectation (k:=k)).toLinearMap
  change JointlyNilpotentAt (fun r=>Q*(K r).toBlocks₂₂) n at hn
  have hbig := jointlyNilpotent_lower_blocks (fun r=>Q*(K r).toBlocks₂₂)
    (fun r=>Q*(K r).toBlocks₂₁) n hn
  have hlim : (S.fockSchurRealization hp).limit=
      (Matrix.fromBlocks (0:Matrix Unit Unit ℂ) 0 0 Q).submatrix
        (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
    apply Matrix.ext
    intro i j
    change Fock.expectation ((Matrix.fromBlocks 0 0 0
      (evalAlgebraMatrix S.inversePolynomial Fock.semicircular))
      ((distinguishedIndexEquiv κ).symm i) ((distinguishedIndexEquiv κ).symm j))=_
    rcases he : (distinguishedIndexEquiv κ).symm i with i' | i' <;>
      rcases hf : (distinguishedIndexEquiv κ).symm j with j' | j'
    all_goals simp [Matrix.submatrix_apply,he,hf,Matrix.fromBlocks,Q,LinearMap.mapMatrix_apply]
  have hk (r:Fin k) : L.K r=(K r).submatrix
      (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
    apply Matrix.ext
    intro i j
    simp [K,Pencil.schurIndexedCoefficient,Matrix.submatrix_apply]
  have hprod (r:Fin k) : (S.fockSchurRealization hp).limit*L.K r=
      (Matrix.fromBlocks (0:Matrix Unit Unit ℂ) 0 (Q*(K r).toBlocks₂₁)
        (Q*(K r).toBlocks₂₂)).submatrix
          (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
    rw [hlim,hk,Matrix.submatrix_mul_equiv]
    have hi : Matrix.fromBlocks (0:Matrix Unit Unit ℂ) 0 0 Q*K r=
        Matrix.fromBlocks 0 0 (Q*(K r).toBlocks₂₁) (Q*(K r).toBlocks₂₂) := by
      conv_lhs => rhs; rw [← Matrix.fromBlocks_toBlocks (K r)]
      simp [Matrix.fromBlocks_multiply]
    rw [hi]
  refine ⟨n+1,?_⟩
  simp_rw [hprod]
  exact jointlyNilpotent_submatrix_equiv _ (distinguishedIndexEquiv κ).symm _ hbig

/-- The finite exceptional set conclusion holds for the physical branch of
any polynomial Schur linearization of the given selfadjoint polynomial. -/
theorem conditionR_outside_finite_set (hp : SelfAdjointPolynomial p) :
    ∃exceptional:Set ℝ,exceptional.Finite ∧
      ∀E∉exceptional,ConditionR (S.fockSchurRealization hp).dysonData E := by
  obtain ⟨n,hn⟩ := S.fock_limit_jointlyNilpotent hp
  let F := S.fockSchurRealization hp
  exact conditionR_outside_finite_set_of_nilpotent_limit F.dysonData F.upperHolomorphic
    F.limit (F.tendsto_M.mono_left inf_le_left) F.limit_hermitian n hn

/-- The arbitrary fixed linearization has an actual physical Dyson solution,
its original polynomial spectral law, and regularity off a finite real set. -/
theorem exists_physical_regular_dyson (S : L.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p) :
    ∃D:DysonData L,UpperHolomorphic D ∧
      (∀z:ℂ,0<z.im → (hermitianImag (D.M z)).PosSemidef) ∧
      (∀z:ℂ,z.im≠0 → D.M z 0 0=
        ∫x,((x:ℂ)-z)⁻¹ ∂(fockSpectralLaw p hp:Measure ℝ)) ∧
      ∃exceptional:Set ℝ,exceptional.Finite ∧ ∀E∉exceptional,ConditionR D E := by
  let F := S.fockSchurRealization hp
  refine ⟨F.dysonData,F.upperHolomorphic,F.imaginary_posSemidef,?_,S.conditionR_outside_finite_set hp⟩
  intro z hz
  change F.M z 0 0=_
  rw [F.physical_entry]
  exact fockSpectralLaw_stieltjes p hp z hz

end Pencil.PolynomialSchurRealization
end PolynomialWigner
