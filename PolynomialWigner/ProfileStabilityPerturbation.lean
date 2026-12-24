import PolynomialWigner.BlockProfileStability

/-! Quantitative preservation of the constant-profile inverse under the actual
O(1/N) diagonal-variance perturbation. -/
noncomputable section
open scoped BigOperators
open Filter
namespace PolynomialWigner

/-- Finite-dimensional inverse stability under an explicitly bounded perturbation. -/
theorem finiteDimensional_bounded_inverse_of_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A B : E →ₗ[ℂ] E) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hA : ∀ x, ‖x‖ ≤ C*‖A x‖) (hpert : ∀ x, ‖A x-B x‖ ≤ δ*‖x‖)
    (hsmall : C*δ ≤ 1/2) :
    ∃ Q : E →ₗ[ℂ] E, (∀ x, Q (B x)=x) ∧ (∀ x, B (Q x)=x) ∧
      (∀ x, ‖Q x‖ ≤ (2*C)*‖x‖) := by
  have hlower (x : E) : ‖x‖ ≤ (2*C)*‖B x‖ := by
    have ht : ‖A x‖ ≤ ‖B x‖+δ*‖x‖ := by
      calc
        _ = ‖B x+(A x-B x)‖ := by congr 1; abel
        _ ≤ ‖B x‖+‖A x-B x‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_left (hpert x) _
    have ha := (hA x).trans (mul_le_mul_of_nonneg_left ht hC)
    have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
    nlinarith
  have hinj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h := hlower x
    rw [hx,norm_zero,mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  let e := LinearEquiv.ofBijective B ⟨hinj,LinearMap.surjective_of_injective hinj⟩
  refine ⟨e.symm.toLinearMap,e.symm_apply_apply,e.apply_symm_apply,?_⟩
  intro x
  have he : B (e.symm x) = x := e.apply_symm_apply x
  simpa only [he] using hlower (e.symm x)

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

/-- The profile stability operator, at a constant solution vector. -/
def Pencil.profileStability (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ)
    (M : InternalMatrix d) (R : Fin (N+1) → InternalMatrix d) :
    Fin (N+1) → InternalMatrix d :=
  fun i => R i - M*L.profileVariance v R i*M

def Pencil.constantProfileStabilityLM (L : Pencil k d) (M : InternalMatrix d) :
    (Fin (N+1) → InternalMatrix d) →ₗ[ℂ] (Fin (N+1) → InternalMatrix d) where
  toFun := L.constantProfileStability M
  map_add' R T := by
    funext i
    simp only [Pencil.constantProfileStability,blockVectorMean_add,Pi.add_apply]
    have hS := (varianceMap L.K).map_add (blockVectorMean R) (blockVectorMean T)
    change L.variance (blockVectorMean R+blockVectorMean T)=_ at hS
    rw [hS]
    noncomm_ring
  map_smul' c R := by
    funext i
    have hmean : blockVectorMean (c • R)=c • blockVectorMean R := by
      simp [blockVectorMean,Finset.smul_sum,smul_smul,mul_comm]
    have hS := (varianceMap L.K).map_smul c (blockVectorMean R)
    change L.variance (c • blockVectorMean R)=c • L.variance (blockVectorMean R) at hS
    simp only [Pencil.constantProfileStability,hmean,hS,Pi.smul_apply,smul_sub,
      mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

theorem Pencil.diagonalProfileCorrection_add (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (R T : Fin (N+1) → InternalMatrix d) :
    L.diagonalProfileCorrection v (R+T)=L.diagonalProfileCorrection v R+L.diagonalProfileCorrection v T := by
  funext i
  simp [Pencil.diagonalProfileCorrection,mul_add,add_mul,smul_add,Finset.sum_add_distrib]

theorem Pencil.diagonalProfileCorrection_smul (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (c : ℂ) (R : Fin (N+1) → InternalMatrix d) :
    L.diagonalProfileCorrection v (c • R)=c • L.diagonalProfileCorrection v R := by
  funext i
  simp only [Pencil.diagonalProfileCorrection,Pi.smul_apply,mul_smul_comm,smul_mul_assoc]
  simp only [smul_comm _ c,← Finset.smul_sum]

def Pencil.profileStabilityLM (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ)
    (M : InternalMatrix d) :
    (Fin (N+1) → InternalMatrix d) →ₗ[ℂ] (Fin (N+1) → InternalMatrix d) where
  toFun := L.profileStability v M
  map_add' R T := by
    funext i
    have h₁ := congrFun ((L.constantProfileStabilityLM M).map_add R T) i
    have h₂ := congrFun (L.diagonalProfileCorrection_add v R T) i
    simp only [Pencil.constantProfileStabilityLM,Pencil.constantProfileStability,
      LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply] at h₁
    simp only [Pi.add_apply] at h₂
    change _=_
    simp only [Pencil.profileStability,Pencil.profileVariance,Pi.add_apply,h₂]
    simp only [mul_add,add_mul]
    have hh := congrArg (fun A => A - M*L.diagonalProfileCorrection v R i*M -
      M*L.diagonalProfileCorrection v T i*M) h₁
    dsimp only at hh
    convert hh using 1 <;> abel
  map_smul' c R := by
    funext i
    have h₁ := congrFun ((L.constantProfileStabilityLM M).map_smul c R) i
    have h₂ := congrFun (L.diagonalProfileCorrection_smul v c R) i
    simp only [Pencil.constantProfileStabilityLM,Pencil.constantProfileStability,
      LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,RingHom.id_apply] at h₁
    simp only [Pi.smul_apply] at h₂
    simp only [Pencil.profileStability,Pencil.profileVariance,Pi.smul_apply,RingHom.id_apply,h₂,
      mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub]
    rw [show c • R i - (M*L.variance (blockVectorMean (c • R))*M + c • (M*L.diagonalProfileCorrection v R i*M)) =
      (c • R i - M*L.variance (blockVectorMean (c • R))*M) - c • (M*L.diagonalProfileCorrection v R i*M) by abel]
    rw [h₁]
    simp only [smul_sub,smul_add]
    abel

/-- Explicit norm of the stability perturbation caused by diagonal variances. -/
theorem Pencil.profileStability_difference_norm_le (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (M : InternalMatrix d) (V : ℝ) (hV : 0 ≤ V)
    (hv : ∀ r i, |v r i-1| ≤ V) (R : Fin (N+1) → InternalMatrix d) :
    ‖L.constantProfileStability M R-L.profileStability v M R‖ ≤
      ((((N+1 : ℕ) : ℝ)⁻¹)*V*(d+1 : ℝ)^4*‖M‖^2*(∑ r, ‖L.K r‖^2))*‖R‖ := by
  have hc := L.diagonalProfileCorrection_norm_le v V hV hv R
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(R i-M*L.variance (blockVectorMean R)*M) -
    (R i-M*(L.variance (blockVectorMean R)+L.diagonalProfileCorrection v R i)*M)‖ ≤ _
  rw [show (R i-M*L.variance (blockVectorMean R)*M) -
    (R i-M*(L.variance (blockVectorMean R)+L.diagonalProfileCorrection v R i)*M) =
    M*L.diagonalProfileCorrection v R i*M by noncomm_ring]
  calc
    _ ≤ (d+1 : ℝ)*((d+1 : ℝ)*‖M‖*‖L.diagonalProfileCorrection v R i‖)*‖M‖ :=
      (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
    _ ≤ (d+1 : ℝ)*((d+1 : ℝ)*‖M‖*
      ((((N+1 : ℕ) : ℝ)⁻¹)*V*(d+1 : ℝ)^2*(∑ r, ‖L.K r‖^2)*‖R‖))*‖M‖ := by
      gcongr
      exact (norm_le_pi_norm _ i).trans hc
    _ = _ := by ring

/-- A small diagonal-variance perturbation has a genuine two-sided inverse,
with a bound independent of N. -/
theorem Pencil.profileStability_bounded_inverse (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (M : InternalMatrix d)
    (C V : ℝ) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hStable : StableWithBound (L.stability M M) C)
    (hv : ∀ r i, |v r i-1| ≤ V)
    (hsmall : (2+C)*((((N+1 : ℕ) : ℝ)⁻¹)*V*(d+1 : ℝ)^4*‖M‖^2*(∑ r, ‖L.K r‖^2)) ≤ 1/2) :
    ∃ Q : (Fin (N+1) → InternalMatrix d) →ₗ[ℂ] (Fin (N+1) → InternalMatrix d),
      (∀ R, Q (L.profileStability v M R)=R) ∧
      (∀ R, L.profileStability v M (Q R)=R) ∧
      (∀ R, ‖Q R‖ ≤ (2*(2+C))*‖R‖) := by
  exact finiteDimensional_bounded_inverse_of_perturbation
    (L.constantProfileStabilityLM M) (L.profileStabilityLM v M) (2+C)
    ((((N+1 : ℕ) : ℝ)⁻¹)*V*(d+1 : ℝ)^4*‖M‖^2*(∑ r, ‖L.K r‖^2))
    (by positivity) (by positivity) (L.constantProfileStability_norm_lower_bound M C hC hStable)
    (L.profileStability_difference_norm_le v M V hV hv) hsmall

/-- For the actual Wigner profile the constant-solution Jacobian is uniformly
invertible for every sufficiently large physical dimension. The threshold is
uniform over every bounded family of stable physical matrices. -/
theorem WignerInput.eventually_profileStability_bounded_inverse
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (L : Pencil k d) (C m : ℝ) (hC : 0≤C) (hm : 0≤m) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ M : InternalMatrix d, ‖M‖≤m →
      StableWithBound (L.stability M M) C →
      ∃ Q : (Fin (N+1) → InternalMatrix d) →ₗ[ℂ] (Fin (N+1) → InternalMatrix d),
        (∀ R, Q (L.profileStability (W.diagonalVarianceProfile (N+1)) M R)=R) ∧
        (∀ R, L.profileStability (W.diagonalVarianceProfile (N+1)) M (Q R)=R) ∧
        (∀ R, ‖Q R‖≤(2*(2+C))*‖R‖) := by
  obtain ⟨V,hV,hv⟩ := W.diagonalVarianceProfile_uniform_bound
  let B : ℝ := (2+C)*(V+1)*(d+1 : ℝ)^4*m^2*(∑ r, ‖L.K r‖^2)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (2*B)
  filter_upwards [Filter.eventually_ge_atTop n₀] with N hN
  intro M hM hStable
  have hprofile : ∀ r i, |W.diagonalVarianceProfile (N+1) r i-1|≤V+1 := by
    intro r i
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (W.diagonalVarianceProfile_nonneg _ _ _),abs_one]
    exact add_le_add_right (hv _ (Nat.succ_pos _) r i) _
  apply L.profileStability_bounded_inverse (W.diagonalVarianceProfile (N+1)) M C (V+1)
    hC (by positivity) hStable hprofile
  have hn : (0 : ℝ)<((N+1 : ℕ) : ℝ) := by positivity
  have hb : 2*B≤((N+1 : ℕ) : ℝ) := by
    have hN' : (n₀ : ℝ)≤N := by exact_mod_cast hN
    push_cast
    linarith
  have hbdiv : B/((N+1 : ℕ) : ℝ)≤1/2 := (div_le_iff₀ hn).mpr (by linarith)
  apply le_trans ?_ hbdiv
  calc
    _ ≤ (2+C)*((((N+1 : ℕ) : ℝ)⁻¹)*(V+1)*(d+1 : ℝ)^4*m^2*(∑ r, ‖L.K r‖^2)) := by
      gcongr
    _ = B/((N+1 : ℕ) : ℝ) := by unfold B; rw [div_eq_mul_inv]; ring

end PolynomialWigner
