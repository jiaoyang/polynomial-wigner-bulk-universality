import PolynomialWigner.AdjointTraceFamily

/-! One-resolvent energy from the same original event as the canonical cuts. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Pencil.SchurRepresentation
variable {k d N : ℕ} {P : Pencil k d} {X : Fin k → Matrix (Fin N) (Fin N) ℂ}

theorem single_physical_hs_scale (S : P.SchurRepresentation X)
    (E η ηs a v M : ℝ) (hη : 0<η) (hηone : η≤1) (hs : ηs=η ∨ ηs= -η) (hM : 0≤M)
    (hDs : L2ActionBound S.D.conjTranspose a) (hV : L2ActionBound S.V v)
    (hG : ∀ i j,‖P.physicalResolvent ((E:ℂ)+(η:ℂ)*Complex.I) X i j‖≤M) :
    Real.sqrt (physicalBlockEnergy (P.physicalResolvent ((E:ℂ)+(ηs:ℂ)*Complex.I) X))≤
      ((d+1:ℝ)*Real.sqrt (schurRowConstant a v M))*Real.sqrt N/Real.sqrt η := by
  have hn : ηs≠0 := by rcases hs with rfl | rfl; exact hη.ne'; exact neg_ne_zero.mpr hη.ne'
  have hdiag : ∀ i,‖schurHermitianResolvent S.D S.V S.H E η i i‖≤M := by
    rintro ⟨u,i⟩
    rw [←S.inverse_eq_schur E η hη.ne']
    exact (matrix_entry_le_opNorm (P.physicalResolvent ((E:ℂ)+(η:ℂ)*Complex.I) X i i) u u).trans (hG i i)
  rw [Pencil.physicalResolvent,S.inverse_eq_schur E ηs hn]
  exact hermitian_schur_physical_hs_scale S.H S.hermitian_H E η ηs hη hηone hs
    S.D S.V S.hermitian_D a v M hM hDs hV hdiag

end Pencil.SchurRepresentation
end PolynomialWigner
