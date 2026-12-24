import PolynomialWigner.SchurPairEnergy

/-! Dimension-free Euclidean operator bounds for Schur resolvents. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

namespace L2ActionBound

theorem mono {A : Matrix m n ℂ} {C D : ℝ} (h : L2ActionBound A C)
    (hC : 0 ≤ C) (hCD : C ≤ D) : L2ActionBound A D := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hCD 2) (by positivity))

theorem mul {A : Matrix l m ℂ} {B : Matrix m n ℂ} {C D : ℝ}
    (hA : L2ActionBound A C) (hB : L2ActionBound B D) : L2ActionBound (A*B) (C*D) := by
  intro x
  rw [←Matrix.mulVec_mulVec]
  exact (hA (B.mulVec x)).trans ((mul_le_mul_of_nonneg_left (hB x) (sq_nonneg C)).trans_eq (by ring))

/-- A harmless factor two avoids any hidden dimensional dependence. -/
theorem add {A B : Matrix m n ℂ} {C D : ℝ}
    (hA : L2ActionBound A C) (hB : L2ActionBound B D) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    L2ActionBound (A+B) (2*(C+D)) := by
  intro x
  have he : ∀ i, ‖(A+B).mulVec x i‖^2 ≤ 2*(‖A.mulVec x i‖^2+‖B.mulVec x i‖^2) := by
    intro i
    rw [Matrix.add_mulVec,Pi.add_apply]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith [sq_nonneg (‖A.mulVec x i‖-‖B.mulVec x i‖)]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => he i)
  simp only [Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum] at hs
  have hx : 0 ≤ ∑ j, ‖x j‖^2 := by positivity
  have hCD : 0 ≤ C*D := mul_nonneg hC hD
  nlinarith [hA x,hB x,mul_nonneg hCD hx,mul_nonneg (sq_nonneg C) hx,mul_nonneg (sq_nonneg D) hx]

end L2ActionBound

section Unitary
variable [DecidableEq n]

theorem l2ActionBound_unitary (U : Matrix n n ℂ) (hU : U.conjTranspose*U=1) : L2ActionBound U 1 := by
  intro x
  have h := entryEnergy_unitary_left U (fun i (_ : Unit) => x i) hU
  simpa only [entryEnergy,Matrix.mul_apply,Matrix.mulVec,dotProduct,Finset.sum_const,
    Finset.card_univ,Fintype.card_unit,nsmul_eq_mul,Nat.cast_one,one_mul,one_pow] using le_of_eq h

theorem l2ActionBound_scalarSpectralResolvent (x : n → ℝ) (E η : ℝ) (hη : η ≠ 0) :
    L2ActionBound (scalarSpectralResolvent x E η) |η|⁻¹ := by
  intro v
  simp only [scalarSpectralResolvent,Matrix.mulVec_diagonal,Pi.mul_apply,norm_mul,mul_pow,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_inv]
  have ha : |η| ≤ ‖(x i : ℂ)-((E : ℂ)+(η : ℂ)*Complex.I)‖ := by
    simpa using Complex.abs_im_le_norm ((x i : ℂ)-((E : ℂ)+(η : ℂ)*Complex.I))
  exact inv_le_inv₀ (lt_of_lt_of_le (abs_pos.mpr hη) ha) (abs_pos.mpr hη) |>.mpr ha

/-- The actual ordinary Hermitian resolvent has its sharp inverse-imaginary-part operator bound. -/
theorem l2ActionBound_hermitian_resolvent (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η : ℝ) (hη : η ≠ 0) :
    L2ActionBound (H-((E : ℂ)+(η : ℂ)*Complex.I) • 1)⁻¹ |η|⁻¹ := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU : U.conjTranspose*U=1 := unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUs : U*U.conjTranspose=1 := unitary.coe_mul_star_self hH.eigenvectorUnitary
  have h := ((l2ActionBound_unitary U hU).mul
    (l2ActionBound_scalarSpectralResolvent hH.eigenvalues E η hη)).mul
      (l2ActionBound_unitary U.conjTranspose (by simpa using hUs))
  rw [hermitian_resolvent_spectral H hH _ (by simpa using hη)]
  simpa only [one_mul,mul_one] using h

/-- The first operator bound of (3.13), from actual bounded Schur coefficients. -/
theorem l2ActionBound_schur_resolvent (D : Matrix m m ℂ) (V : Matrix m n ℂ)
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (E η : ℝ) (hη : 0 < |η|) (hηone : |η| ≤ 1)
    (d v : ℝ) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hD : L2ActionBound D d) (hV : L2ActionBound V v) (hVs : L2ActionBound V.conjTranspose v) :
    L2ActionBound (schurHermitianResolvent D V H E η) (2*(d+v^2)/|η|) := by
  have hg := l2ActionBound_hermitian_resolvent H hH E η (abs_pos.mp hη)
  have hs := hD.add ((hV.mul hg).mul hVs) hd (by positivity)
  apply hs.mono (by positivity)
  apply (le_div_iff₀ hη).mpr
  have he : (v*|η|⁻¹*v)*|η|=v^2 := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left hηone hd]

end Unitary
end PolynomialWigner
