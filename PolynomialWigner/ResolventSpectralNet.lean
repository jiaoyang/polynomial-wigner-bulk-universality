import PolynomialWigner.SchurDiagonalInverse
import PolynomialWigner.DysonContinuation

/-! Exact spectral continuity estimates and finite-net transfer for actual
resolvents. Polynomial physical-dimension factors are harmless for fine nets. -/
noncomputable section
open scoped BigOperators
open Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

/-- The actual spectral resolvent identity in physical blocks. -/
theorem Pencil.physicalResolvent_spectral_difference (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r)
    (z w : ℂ) (hz : z.im≠0) (hw : w.im≠0) (i j : Fin N) :
    P.physicalResolvent z X i j-P.physicalResolvent w X i j =
      (z-w) • ∑ l, P.physicalResolvent z X i l*distinguished d*P.physicalResolvent w X l j := by
  have hzU : IsUnit (P.evaluate z X) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hP _ X z hX hz).1)
  have hwU : IsUnit (P.evaluate w X) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hP _ X w hX hw).1)
  have he : (physicalLift (P.constant w)-P.physicalRandomPart X)-
      (physicalLift (P.constant z)-P.physicalRandomPart X) =
      (z-w) • (physicalLift (distinguished d) : Matrix (Fin N) (Fin N) (InternalMatrix d)) := by
    ext a b α γ
    by_cases hab : a=b
    · subst b
      simp [physicalLift,Pencil.constant,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
      ring
    · simp [physicalLift,Matrix.diagonal,hab]
  have h := congrArg (fun A : Matrix (Fin N) (Fin N) (InternalMatrix d) => A i j)
    (resolvent_identity (physicalLift (P.constant z)-P.physicalRandomPart X)
      (physicalLift (P.constant w)-P.physicalRandomPart X)
      (P.physicalResolvent z X) (P.physicalResolvent w X) (physicalLift (distinguished d)) z w
      (P.physicalBlock_resolvent_identity_right z X hzU)
      (P.physicalBlock_resolvent_identity w X hwU) he)
  simpa [physicalLift,Matrix.mul_apply,Matrix.diagonal_apply] using h

/-- A crude spectral Lipschitz estimate with only a polynomial N loss,
sufficient to transfer polynomial-grid events to a spectral continuum. -/
theorem Pencil.physicalResolvent_spectral_norm_sub_le (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r)
    (z w : ℂ) (hz : z.im≠0) (hw : w.im≠0)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hGz : ∀ i j, ‖P.physicalResolvent z X i j‖≤A)
    (hGw : ∀ i j, ‖P.physicalResolvent w X i j‖≤B) (i j : Fin N) :
    ‖P.physicalResolvent z X i j-P.physicalResolvent w X i j‖≤‖z-w‖*(N : ℝ)*A*B := by
  rw [P.physicalResolvent_spectral_difference hP X hX z w hz hw i j,norm_smul]
  calc
    _ ≤ ‖z-w‖*∑ l, ‖P.physicalResolvent z X i l*distinguished d*P.physicalResolvent w X l j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖z-w‖*∑ _l : Fin N, A*B := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro l _
      exact (norm_distinguished_sandwich_le _ _).trans
        (mul_le_mul (hGz i l) (hGw l j) (norm_nonneg _) hA)
    _ = _ := by simp; ring

/-- Condition R supplies the uniform deterministic Lipschitz constant needed
beside the random resolvent when transferring a net. -/
theorem conditionR_lipschitz_bound {P : Pencil k d} (D : DysonData P) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ z ∈ upperStrip E δ, ∀ w ∈ upperStrip E δ,
      ‖D.M z-D.M w‖≤C*‖z-w‖ := by
  obtain ⟨δ,C,hδ,hC,hderiv⟩ := conditionR_derivative_bound D E hR hHol
  have hLip : LipschitzOnWith ⟨C^3,(pow_pos hC 3).le⟩ D.M (upperStrip E δ) := by
    apply (convex_upperStrip E δ).lipschitzOnWith_of_nnnorm_deriv_le
    · intro z hz
      exact hHol z hz.2
    · exact hderiv
  refine ⟨δ,C^3,hδ,pow_pos hC 3,?_⟩
  intro z hz w hw
  simpa only [dist_eq_norm,NNReal.coe_mk] using hLip.dist_le_mul z hz w hw

/-- Actual diagonal/off-diagonal estimates extend from a covering net.
The result is deterministic and can be applied on one already-proved grid event. -/
theorem Pencil.physicalResolvent_deviation_of_net (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r)
    (s : Set ℂ) (grid : Finset ℂ) (hgrid : ∀ w∈grid, w∈s)
    (hoff : ∀ z∈s, z.im≠0)
    (r C L δ : ℝ) (hr : 0≤r) (hC : 0≤C) (hL : 0≤L)
    (hcover : ∀ z∈s, ∃ w∈grid, ‖z-w‖≤r)
    (hG : ∀ z∈s, ∀ i j, ‖P.physicalResolvent z X i j‖≤C)
    (hM : ∀ z∈s, ∀ w∈s, ‖D.M z-D.M w‖≤L*‖z-w‖)
    (hestimate : ∀ w∈grid, ∀ i j,
      ‖P.physicalResolvent w X i j-(if i=j then D.M w else 0)‖≤δ) :
    ∀ z∈s, ∀ i j, ‖P.physicalResolvent z X i j-(if i=j then D.M z else 0)‖≤
      δ+r*((N : ℝ)*C^2+L) := by
  intro z hz i j
  obtain ⟨w,hw,hzw⟩ := hcover z hz
  have hwS := hgrid w hw
  have hdiff := P.physicalResolvent_spectral_norm_sub_le hP X hX z w
    (hoff z hz) (hoff w hwS) C C hC hC (hG z hz) (hG w hwS) i j
  have hdiff' : ‖P.physicalResolvent z X i j-P.physicalResolvent w X i j‖≤r*(N : ℝ)*C^2 := by
    apply hdiff.trans
    nlinarith [mul_le_mul_of_nonneg_right hzw (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg C))]
  by_cases hij : i=j
  · subst j
    simp only [ite_true] at ⊢ hestimate
    have hm : ‖D.M w-D.M z‖≤L*r := by
      rw [norm_sub_rev]
      exact (hM z hz w hwS).trans (mul_le_mul_of_nonneg_left hzw hL)
    have he : P.physicalResolvent z X i i-D.M z =
        (P.physicalResolvent z X i i-P.physicalResolvent w X i i)+
        (P.physicalResolvent w X i i-D.M w)+(D.M w-D.M z) := by abel
    rw [he]
    apply ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans
    have hg := hestimate w hw i i
    simp only [ite_true] at hg
    nlinarith
  · simp only [hij,ite_false,sub_zero] at ⊢
    have hg := hestimate w hw i j
    simp only [hij,ite_false,sub_zero] at hg
    have he : P.physicalResolvent z X i j =
        (P.physicalResolvent z X i j-P.physicalResolvent w X i j)+P.physicalResolvent w X i j := by abel
    rw [he]
    apply (norm_add_le _ _).trans
    nlinarith [mul_nonneg hr hL]

end PolynomialWigner
