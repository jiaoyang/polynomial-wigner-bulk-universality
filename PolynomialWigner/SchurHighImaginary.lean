import PolynomialWigner.SchurBootstrapWard

/-! Quantitative high-imaginary initialization reduction. The actual averaged
resolvent is close to the normalized trace of its polynomial Schur background. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- A Euclidean action bound controls each scalar entry without a dimension loss. -/
theorem L2ActionBound.entry_norm_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {C : ℝ} (hA : L2ActionBound A C) (hC : 0≤C) (i : m) (j : n) : ‖A i j‖≤C := by
  classical
  have h := hA (Pi.single j 1)
  simp only [Matrix.mulVec_single_one] at h
  have hs : (∑ k : n, ‖(Pi.single j 1 : n → ℂ) k‖^2)=1 := by
    simp [Pi.single_apply,apply_ite]
  rw [hs,mul_one] at h
  have hi : ‖A i j‖^2≤C^2 :=
    (Finset.single_le_sum (fun t _ => sq_nonneg ‖A t j‖) (Finset.mem_univ i)).trans h
  nlinarith [norm_nonneg (A i j)]

namespace Pencil.SchurRepresentation
variable {k d N : ℕ} {P : Pencil k d} {X : Fin k → Matrix (Fin N) (Fin N) ℂ}

/-- At large height, every block is close to the actual polynomial background. -/
theorem physicalResolvent_sub_background_norm_le (S : P.SchurRepresentation X)
    (E η v : ℝ) (hη : 0<η) (hv : 0≤v) (hV : L2ActionBound S.V v)
    (i j : Fin N) :
    ‖P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i j-physicalBlocks S.D i j‖≤v^2/η := by
  have hg := l2ActionBound_hermitian_resolvent S.H S.hermitian_H E η hη.ne'
  have hprod := (hV.mul hg).mul (hV.conjTranspose hv)
  have hprod' : L2ActionBound (S.V*(S.H-((E : ℂ)+(η : ℂ)*Complex.I) • 1)⁻¹*S.V.conjTranspose) (v^2/η) := by
    convert hprod using 1
    rw [abs_of_pos hη,div_eq_mul_inv]
    ring
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro α γ
  have he : (P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i j-physicalBlocks S.D i j) α γ =
      (S.V*(S.H-((E : ℂ)+(η : ℂ)*Complex.I) • 1)⁻¹*S.V.conjTranspose) (α,i) (γ,j) := by
    change (P.evaluate ((E : ℂ)+(η : ℂ)*Complex.I) X)⁻¹ (α,i) (γ,j)-S.D (α,i) (γ,j)=_
    rw [S.inverse_eq _ (by simpa using hη.ne')]
    simp only [Matrix.add_apply,add_sub_cancel_left]
  rw [he]
  exact hprod'.entry_norm_le (by positivity) _ _

end Pencil.SchurRepresentation

namespace Pencil.SchurRepresentation
variable {k d N : ℕ} {P : Pencil k d}
  {X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ}

/-- Actual normalized trace of the polynomial Schur background. -/
def backgroundMean (S : P.SchurRepresentation X) : InternalMatrix d :=
  blockVectorMean (fun i => physicalBlocks S.D i i)

/-- The averaged resolvent differs from its polynomial background trace by
at most ‖V‖²/η. Wigner polynomial trace convergence can therefore initialize it. -/
theorem resolventMean_sub_backgroundMean_norm_le (S : P.SchurRepresentation X)
    (E η v : ℝ) (hη : 0<η) (hv : 0≤v) (hV : L2ActionBound S.V v) :
    ‖P.resolventMean ((E : ℂ)+(η : ℂ)*Complex.I) X-S.backgroundMean‖≤v^2/η := by
  have he : P.resolventMean ((E : ℂ)+(η : ℂ)*Complex.I) X-S.backgroundMean =
      blockVectorMean (fun i => P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i-physicalBlocks S.D i i) := by
    rw [show (fun i => P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i-physicalBlocks S.D i i)=
      (fun i => P.physicalResolvent ((E : ℂ)+(η : ℂ)*Complex.I) X i i)-(fun i => physicalBlocks S.D i i) by rfl,
      blockVectorMean_sub]
    rfl
  rw [he]
  apply (norm_blockVectorMean_le _).trans
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact S.physicalResolvent_sub_background_norm_le E η v hη hv hV i i

/-- Quantitative reduction of the initial averaged Dyson error to the actual
background trace and the deterministic auxiliary limit. -/
theorem resolventMean_initial_error_bound (S : P.SchurRepresentation X)
    (D : DysonData P) (Mlimit : InternalMatrix d)
    (E η v : ℝ) (hη : 0<η) (hv : 0≤v) (hV : L2ActionBound S.V v) :
    ‖P.resolventMean ((E : ℂ)+(η : ℂ)*Complex.I) X-D.M ((E : ℂ)+(η : ℂ)*Complex.I)‖≤
      v^2/η+‖S.backgroundMean-Mlimit‖+‖D.M ((E : ℂ)+(η : ℂ)*Complex.I)-Mlimit‖ := by
  have he : P.resolventMean ((E : ℂ)+(η : ℂ)*Complex.I) X-D.M ((E : ℂ)+(η : ℂ)*Complex.I) =
      (P.resolventMean ((E : ℂ)+(η : ℂ)*Complex.I) X-S.backgroundMean)+
      (S.backgroundMean-Mlimit)+(Mlimit-D.M ((E : ℂ)+(η : ℂ)*Complex.I)) := by abel
  rw [he]
  apply ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans
  rw [norm_sub_rev Mlimit]
  exact add_le_add_right (add_le_add_right
    (S.resolventMean_sub_backgroundMean_norm_le E η v hη hv hV) _) _

end Pencil.SchurRepresentation
end PolynomialWigner
