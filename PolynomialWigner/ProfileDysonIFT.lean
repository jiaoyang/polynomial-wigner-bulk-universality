import PolynomialWigner.DysonIFT
import PolynomialWigner.RegularizedFockDyson
import PolynomialWigner.PerturbedProfileStability
import PolynomialWigner.ProfileDysonQuadratic

/-! Actual analytic implicit-function theorem for a finite variance-profile
Dyson equation. Its Jacobian is invertible by the proved profile stability. -/
noncomputable section
open scoped BigOperators Topology
open Filter Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1500000
variable {k d N : ℕ}

abbrev ProfileVector (d N : ℕ) := Fin (N+1) → InternalMatrix d

def Pencil.profileConstant (L : Pencil k d) (u : ℝ) (z : ℂ) : ProfileVector d N :=
  (fun _ => L.K₀-(u*Complex.I) • (1 : InternalMatrix d)) -
    z • (fun _ => distinguished d)

@[simp] theorem Pencil.profileConstant_apply (L : Pencil k d) (u : ℝ) (z : ℂ) (i : Fin (N+1)) :
    L.profileConstant u z i = L.regularizedConstant z u := by
  dsimp [Pencil.profileConstant,Pencil.regularizedConstant,Pencil.constant]
  abel

def Pencil.profileVarianceCLM (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) :
    ProfileVector d N →L[ℂ] ProfileVector d N := (L.profileVarianceLM v).toContinuousLinearMap
@[simp] theorem Pencil.profileVarianceCLM_apply (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ)
    (R : ProfileVector d N) : L.profileVarianceCLM v R = L.profileVariance v R := rfl

/-- Matrix multiplication as a continuous bilinear map for the fixed entrywise norm. -/
def profileVectorMulCLM (d N : ℕ) :
    ProfileVector d N →L[ℂ] ProfileVector d N →L[ℂ] ProfileVector d N :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℂ (ProfileVector d N)))

@[simp] theorem profileVectorMulCLM_apply (A B : ProfileVector d N) :
    profileVectorMulCLM d N A B = A * B := rfl

/-- The augmented polynomial equation; the desired value is `(z, 1)`. -/
def Pencil.profileDysonPolynomial (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) (p : ℂ × ProfileVector d N) :
    ℂ × ProfileVector d N := (p.1, (L.profileConstant u p.1 - L.profileVariance v p.2) * p.2)

/-- Derivative of the affine factor `K(z)-S[M]`. -/
def Pencil.profileDysonAffineDerivative (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) :
    (ℂ × ProfileVector d N) →L[ℂ] ProfileVector d N :=
  -(ContinuousLinearMap.fst ℂ ℂ (ProfileVector d N)).smulRight (fun _ : Fin (N+1) => distinguished d) -
    (L.profileVarianceCLM v).comp (ContinuousLinearMap.snd ℂ ℂ (ProfileVector d N))

@[simp] theorem Pencil.profileDysonAffineDerivative_apply (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) (q : ℂ × ProfileVector d N) :
    L.profileDysonAffineDerivative v q = -q.1 • (fun _ : Fin (N+1) => distinguished d) - L.profileVariance v q.2 := by
  simp [Pencil.profileDysonAffineDerivative, neg_smul]

/-- The full augmented Jacobian. -/
def Pencil.profileDysonJacobian (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) (p : ℂ × ProfileVector d N) :
    (ℂ × ProfileVector d N) →L[ℂ] (ℂ × ProfileVector d N) :=
  (ContinuousLinearMap.fst ℂ ℂ (ProfileVector d N)).prod
    ((profileVectorMulCLM d N).precompR (ℂ × ProfileVector d N)
      (L.profileConstant u p.1 - L.profileVariance v p.2) (ContinuousLinearMap.snd ℂ ℂ (ProfileVector d N)) +
    (profileVectorMulCLM d N).precompL (ℂ × ProfileVector d N) (L.profileDysonAffineDerivative v) p.2)

@[simp] theorem Pencil.profileDysonJacobian_apply (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) (p q : ℂ × ProfileVector d N) :
    L.profileDysonJacobian v u p q = (q.1,
      (L.profileConstant u p.1 - L.profileVariance v p.2) * q.2 +
        (-q.1 • (fun _ : Fin (N+1) => distinguished d) - L.profileVariance v q.2) * p.2) := by
  simp [Pencil.profileDysonJacobian, ContinuousLinearMap.precompR, ContinuousLinearMap.precompL, neg_smul, sub_mul, neg_mul, smul_mul_assoc]

/-- The augmented Dyson map is polynomial, hence smooth. -/
theorem Pencil.profileDysonPolynomial_contDiff (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) :
    ContDiff ℂ 1 (L.profileDysonPolynomial v u) := by
  apply contDiff_fst.prodMk
  apply (profileVectorMulCLM d N).isBoundedBilinearMap.contDiff.comp₂
  · exact (contDiff_const.sub (contDiff_fst.smul contDiff_const)).sub
      ((L.profileVarianceCLM v).contDiff.comp contDiff_snd)
  · exact contDiff_snd

/-- Fréchet differentiation of the actual polynomial Dyson map. -/
theorem Pencil.hasFDerivAt_profileDysonPolynomial (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) (p : ℂ × ProfileVector d N) :
    HasFDerivAt (L.profileDysonPolynomial v u) (L.profileDysonJacobian v u p) p := by
  have hA : HasFDerivAt (fun q : ℂ × ProfileVector d N =>
      L.profileConstant u q.1 - L.profileVariance v q.2) (L.profileDysonAffineDerivative v) p := by
    simpa only [Pencil.profileConstant, Pencil.profileDysonAffineDerivative, zero_sub,
      Function.comp_def, Pencil.profileVarianceCLM_apply] using
      ((hasFDerivAt_const (fun _ : Fin (N+1) => L.K₀-(u*Complex.I) • (1 : InternalMatrix d)) p).sub
        ((hasFDerivAt_fst (p := p)).smul_const (fun _ : Fin (N+1) => distinguished d))).sub
        ((L.profileVarianceCLM v).hasFDerivAt.comp p (hasFDerivAt_snd (p := p)))
  exact (hasFDerivAt_fst (p := p)).prodMk ((profileVectorMulCLM d N).hasFDerivAt_of_bilinear
    hA (hasFDerivAt_snd (p := p)))

/-- The invertibility needed for IFT follows from actual same-sign stability;
it is not a separate nondegeneracy assumption. -/
theorem Pencil.profileDysonJacobian_injective (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) (z : ℂ) (M : ProfileVector d N)
    (hDyson : (L.profileConstant u z - L.profileVariance v M) * M = 1)
    (hStable : Function.Injective (L.variableProfileStability v M)) :
    Function.Injective (L.profileDysonJacobian v u (z, M)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨w, R⟩ h
  change L.profileDysonJacobian v u (z, M) (w, R) = 0 at h
  rw [Pencil.profileDysonJacobian_apply] at h
  have hw : w = 0 := congrArg Prod.fst h
  have hR : (L.profileConstant u z - L.profileVariance v M) * R + (-w • (fun _ : Fin (N+1) => distinguished d) - L.profileVariance v R) * M = 0 :=
    by simpa only [Pencil.profileDysonJacobian_apply] using congrArg Prod.snd h
  simp only [hw, neg_zero, zero_smul, zero_sub, neg_mul] at hR
  have hStab : L.variableProfileStability v M R = 0 := by
    funext i
    have hi := congrFun hR i
    have hLeft : M i * (L.profileConstant u z i - L.profileVariance v M i) = 1 :=
      Matrix.mul_eq_one_comm.mp (congrFun hDyson i)
    have hMult := congrArg (fun A => M i * A) hi
    change M i * ((L.profileConstant u z i - L.profileVariance v M i) * R i +
      -(L.profileVariance v R i * M i)) = M i * 0 at hMult
    rw [mul_add, ← mul_assoc (M i) (L.profileConstant u z i - L.profileVariance v M i),
      hLeft,one_mul,mul_zero] at hMult
    simpa only [Pencil.variableProfileStability,mul_neg,sub_eq_add_neg,mul_assoc] using hMult
  have hRzero : R = 0 := hStable (hStab.trans (L.variableProfileStabilityLM v M).map_zero.symm)
  exact Prod.ext hw hRzero

/-- The augmented Jacobian as a continuous linear equivalence. -/
def Pencil.profileDysonJacobianEquiv (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) (z : ℂ) (M : ProfileVector d N)
    (hDyson : (L.profileConstant u z - L.profileVariance v M) * M = 1)
    (hStable : Function.Injective (L.variableProfileStability v M)) :
    (ℂ × ProfileVector d N) ≃L[ℂ] (ℂ × ProfileVector d N) :=
  (LinearEquiv.ofBijective (L.profileDysonJacobian v u (z, M)).toLinearMap
    ⟨L.profileDysonJacobian_injective v u z M hDyson hStable,
      LinearMap.surjective_of_injective (L.profileDysonJacobian_injective v u z M hDyson hStable)⟩).toContinuousLinearEquiv

/-- The analytic implicit-function conclusion for a stable finite-dimensional
Dyson solution. The last clause is local uniqueness and identifies the new
analytic solution with any continuous physical branch approaching the point. -/
theorem exists_analytic_profileDyson_branch (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) (z : ℂ) (M : ProfileVector d N)
    (hDyson : (L.profileConstant u z - L.profileVariance v M) * M = 1)
    (hStable : Function.Injective (L.variableProfileStability v M)) :
    ∃ F : ℂ → ProfileVector d N, AnalyticAt ℂ F z ∧ F z = M ∧
      (∀ᶠ w in 𝓝 z, (L.profileConstant u w - L.profileVariance v (F w)) * F w = 1) ∧
      (∀ᶠ p : ℂ × ProfileVector d N in 𝓝 (z, M),
        (L.profileConstant u p.1 - L.profileVariance v p.2) * p.2 = 1 → F p.1 = p.2) := by
  let e := L.profileDysonJacobianEquiv v u z M hDyson hStable
  have hDeriv : HasFDerivAt (L.profileDysonPolynomial v u) (e : _ →L[ℂ] _) (z, M) :=
    L.hasFDerivAt_profileDysonPolynomial v u (z, M)
  have hSmooth : ContDiffAt ℂ 1 (L.profileDysonPolynomial v u) (z, M) :=
    (L.profileDysonPolynomial_contDiff v u).contDiffAt
  have hStrict := hSmooth.hasStrictFDerivAt' hDeriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  let G := hSmooth.localInverse hDeriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  let F := fun w : ℂ => (G (w, (1 : ProfileVector d N))).2
  have hValue : L.profileDysonPolynomial v u (z, M) = (z, 1) := by
    simp only [Pencil.profileDysonPolynomial, hDyson]
  have hG : G (z, 1) = (z, M) := by
    rw [← hValue]
    exact hSmooth.localInverse_apply_image hDeriv (by norm_num)
  have hGSmooth : ContDiffAt ℂ 1 G (z, 1) := by
    rw [← hValue]
    exact hSmooth.to_localInverse hDeriv (by norm_num)
  have hFSmooth : ContDiffAt ℂ 1 F z :=
    contDiff_snd.contDiffAt.comp z
      (hGSmooth.comp z (contDiff_id.prodMk contDiff_const).contDiffAt)
  have hAnalytic : AnalyticAt ℂ F z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hFSmooth.eventually (by norm_num)] with w hw
    exact hw.differentiableAt (by norm_num)
  refine ⟨F, hAnalytic, congrArg Prod.snd hG, ?_, ?_⟩
  · have hRight : ∀ᶠ p in 𝓝 (z, (1 : ProfileVector d N)), L.profileDysonPolynomial v u (G p) = p := by
      rw [← hValue]
      exact hStrict.eventually_right_inverse
    have hLift : Tendsto (fun w : ℂ => (w, (1 : ProfileVector d N))) (𝓝 z) (𝓝 (z, 1)) :=
      (continuous_id.prodMk continuous_const).tendsto z
    filter_upwards [hLift.eventually hRight] with w hw
    have hfst : (G (w, 1)).1 = w := congrArg Prod.fst hw
    have hsnd := congrArg Prod.snd hw
    change (L.profileConstant u (G (w, 1)).1 - L.profileVariance v (F w)) * F w = 1 at hsnd
    rwa [hfst] at hsnd
  · have hLeft : ∀ᶠ p in 𝓝 (z, M), G (L.profileDysonPolynomial v u p) = p :=
      hStrict.eventually_left_inverse
    filter_upwards [hLeft] with p hp
    intro hEq
    change (G (p.1, 1)).2 = p.2
    have hP : L.profileDysonPolynomial v u p = (p.1, 1) := by
      simp only [Pencil.profileDysonPolynomial, hEq]
    rw [← hP, hp]


/-- The constructed bounded left inverse discharges the injectivity hypothesis
of the analytic implicit-function theorem. -/
theorem Pencil.profileStability_injective_of_left_inverse (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (M : ProfileVector d N)
    (Q : ProfileVector d N →ₗ[ℂ] ProfileVector d N)
    (hQ : ∀H,Q (L.variableProfileStability v M H)=H) :
    Function.Injective (L.variableProfileStability v M) := by
  intro A B h
  simpa only [hQ] using congrArg Q h

/-- Every continuous choice of genuine, stable profile solutions is analytic.
The continuity and inverse premises are supplied by the quantitative profile
comparison and uniform construction. -/
theorem analyticAt_profileDyson_of_continuous (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) (z : ℂ) (R : ℂ → ProfileVector d N)
    (hc : ContinuousAt R z)
    (hEq : ∀ᶠw in 𝓝 z,∀i,
      (L.regularizedConstant w u-L.profileVariance v (R w) i)*R w i=1)
    (hStable : Function.Injective (L.variableProfileStability v (R z))) :
    AnalyticAt ℂ R z := by
  have hAt : (L.profileConstant u z-L.profileVariance v (R z))*R z=1 := by
    funext i
    simpa only [Pi.mul_apply,Pi.sub_apply,Pencil.profileConstant_apply,Pi.one_apply] using
      hEq.self_of_nhds i
  obtain ⟨F,hF,hFz,_,hUnique⟩ := exists_analytic_profileDyson_branch L v u z (R z) hAt hStable
  have hPair : Tendsto (fun w=> (w,R w)) (𝓝 z) (𝓝 (z,R z)) := tendsto_id.prodMk_nhds hc
  apply hF.congr
  filter_upwards [hPair.eventually hUnique,hEq] with w hw he
  exact (hw (by funext i; simpa only [Pi.mul_apply,Pi.sub_apply,
    Pencil.profileConstant_apply,Pi.one_apply] using he i))

/-- Convenient two-sided-inverse form for the actual regularized profile. -/
theorem analyticAt_profileDyson_of_continuous_inverse (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (u : ℝ) (z : ℂ) (R : ℂ → ProfileVector d N)
    (hc : ContinuousAt R z)
    (hEq : ∀ᶠw in 𝓝 z,∀i,
      (L.regularizedConstant w u-L.profileVariance v (R w) i)*R w i=1)
    (Q : ProfileVector d N →ₗ[ℂ] ProfileVector d N)
    (hQ : ∀H,Q (L.variableProfileStability v (R z) H)=H) :
    AnalyticAt ℂ R z :=
  analyticAt_profileDyson_of_continuous L v u z R hc hEq
    (L.profileStability_injective_of_left_inverse v (R z) Q hQ)

end PolynomialWigner
