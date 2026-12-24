import PolynomialWigner.RegularizedDysonBootstrap
import PolynomialWigner.RegularizedFockContinuity
import PolynomialWigner.DiagonalVarianceDyson

/-! The diagonal-variance profile construction is uniform while the genuine
Fock regularization is removed. Both the O(1/N) profile correction and the
O(u) removal error have constants independent of z and N. -/
noncomputable section
open scoped Topology
open Filter Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Pencil k (Fintype.card ι)}
set_option maxHeartbeats 1200000

lemma FockSchurRealization.regularizedM_dyson_mul
    (S : FockSchurRealization (ι:=ι) L) (z : ℂ) (hz : 0<z.im)
    (u : ℝ) (hu : 0≤u) :
    (L.regularizedConstant z u-L.variance (L.regularizedM z u))*L.regularizedM z u=1 := by
  rcases eq_or_lt_of_le hu with rfl|hu
  · rw [S.regularizedM_zero z hz.ne',L.regularizedConstant_zero,←S.M_dyson z hz.ne']
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (S.M_det_ne_zero z hz.ne'))
  · rw [←L.regularizedM_dyson hz.le hu]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (L.regularizedM_det_ne_zero hz.le hu))

/-- Uniform norm and same-sign stability bounds for the actual regularized
physical Fock branch, including u=0. -/
theorem FockSchurRealization.conditionR_regularizedM_bounds
    (S : FockSchurRealization (ι:=ι) L) (E : ℝ) (hR : ConditionR S.dysonData E) :
    ∃δ u₀ K C : ℝ,0<δ ∧ 0<u₀ ∧ 0<K ∧ 0<C ∧ ∀z : ℂ,
      |z.re-E|<δ → 0<z.im → ∀u∈Icc 0 u₀,
        ‖L.regularizedM z u-S.M z‖≤K*u ∧ ‖L.regularizedM z u‖≤C ∧
        StableWithBound (L.stability (L.regularizedM z u) (L.regularizedM z u)) C := by
  obtain ⟨δ,C,hδ,hC,hreg⟩ := hR
  obtain ⟨u₀,K,hu₀,hK,hbound⟩ := L.exists_uniform_regularized_dyson_bounds C C hC.le hC.le
  refine ⟨δ,u₀,K,2*C+1,hδ,hu₀,hK,by positivity,?_⟩
  intro z hz hy u hu
  obtain ⟨hM,_,hStable⟩ := hreg z hz hy
  have hdyson : S.M z*(L.constant z-L.variance (S.M z))=1 := by
    rw [←S.M_dyson z hy.ne']
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (S.M_det_ne_zero z hy.ne'))
  have h := hbound (L.constant z) (S.M z) (L.regularizedM z) hdyson hM hStable
    (S.continuousOn_regularizedM z hy) (S.regularizedM_zero z hy.ne')
    (fun t ht=>S.regularizedM_dyson_mul z hy t ht.le) u hu
  refine ⟨h.1,h.2.1.trans (by linarith),?_⟩
  obtain ⟨Q,hQL,hQR,hQ⟩ := h.2.2
  exact ⟨Q,hQL,hQR,fun H=>(hQ H).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg H))⟩

/-- Actual Wigner diagonal variances admit uniformly stable profile solutions
around the genuine damped Fock branch. The last bound controls removal of the
regularization without any N-dependent lower bound on u. -/
theorem WignerInput.conditionR_regularized_profileDyson_exists
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (S : FockSchurRealization (ι:=ι) L) (E : ℝ) (hR : ConditionR S.dysonData E) :
    ∃δ u₀ K K₀ C : ℝ,0<δ ∧ 0<u₀ ∧ 0≤K ∧ 0<K₀ ∧ 0<C ∧
      ∀ᶠN : ℕ in atTop,∀z : ℂ,|z.re-E|<δ → 0<z.im → ∀u∈Icc 0 u₀,
      ∃R : Fin (N+1)→InternalMatrix (Fintype.card ι),
        ‖R-(fun _=>L.regularizedM z u)‖≤K/((N+1:ℕ):ℝ) ∧
        (∀i,(R i).det≠0) ∧
        (∀i,(R i)⁻¹=L.regularizedConstant z u-
          L.profileVariance (W.diagonalVarianceProfile (N+1)) R i) ∧
        (∃Q:(Fin (N+1)→InternalMatrix (Fintype.card ι))→ₗ[ℂ](Fin (N+1)→InternalMatrix (Fintype.card ι)),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R (Q H)=H) ∧
          (∀H,‖Q H‖≤C*‖H‖)) ∧
        ‖R-(fun _=>S.M z)‖≤K/((N+1:ℕ):ℝ)+K₀*u := by
  obtain ⟨δ,u₀,K₀,C,hδ,hu₀,hK₀,hC,hbound⟩ := S.conditionR_regularizedM_bounds E hR
  obtain ⟨K,hK,hprofile⟩ := W.eventually_exists_stable_profileDyson L C C hC.le hC.le
  refine ⟨δ,u₀,K,K₀,4*(2+C),hδ,hu₀,hK,hK₀,by positivity,?_⟩
  filter_upwards [hprofile] with N hN
  intro z hz hy u hu
  obtain ⟨hnear,hM,hStable⟩ := hbound z hz hy u hu
  obtain ⟨R,hR,hdet,hEq,hQ⟩ := hN (L.regularizedConstant z u) (L.regularizedM z u)
    (S.regularizedM_dyson_mul z hy u hu.1) hM hStable
  refine ⟨R,hR,hdet,hEq,hQ,?_⟩
  have hconst : ‖(fun _ : Fin (N+1)=>L.regularizedM z u)-(fun _=>S.M z)‖≤K₀*u := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK₀.le hu.1)).mpr
    intro i
    exact hnear
  calc
    _ = ‖(R-(fun _=>L.regularizedM z u))+((fun _=>L.regularizedM z u)-(fun _=>S.M z))‖ := by
      congr 1
      abel
    _ ≤ ‖R-(fun _=>L.regularizedM z u)‖+‖(fun _ : Fin (N+1)=>L.regularizedM z u)-(fun _=>S.M z)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hR hconst

end PolynomialWigner
