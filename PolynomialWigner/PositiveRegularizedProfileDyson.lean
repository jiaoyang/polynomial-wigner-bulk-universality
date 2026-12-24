import PolynomialWigner.RegularizedProfileDyson
import PolynomialWigner.PositiveProfileDyson
import PolynomialWigner.RegularizedFockPositivity

/-! The true positive profile Dyson branch under full regularization, with
uniform stability and explicit errors for the two approximation parameters. -/
noncomputable section
open scoped Topology ComplexOrder Matrix
open Filter Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Pencil k (Fintype.card ι)}

theorem WignerInput.conditionR_positive_regularized_profileDyson_exists
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (S : FockSchurRealization (ι:=ι) L) (E : ℝ) (hR : ConditionR S.dysonData E) :
    ∃δ u₀ K K₀ C : ℝ,0<δ ∧ 0<u₀ ∧ 0≤K ∧ 0<K₀ ∧ 0<C ∧
      ∀ᶠN : ℕ in atTop,∀z : ℂ,|z.re-E|<δ → 0<z.im → ∀u∈Ioc 0 u₀,
      ∃R : Fin (N+1)→InternalMatrix (Fintype.card ι),
        ‖R-(fun _=>L.regularizedM z u)‖≤K/((N+1:ℕ):ℝ) ∧
        (∀i,(hermitianImag (R i)).PosDef) ∧
        (∀i,(R i).det≠0) ∧
        (∀i,(R i)⁻¹=L.regularizedConstant z u-
          L.profileVariance (W.diagonalVarianceProfile (N+1)) R i) ∧
        (∃Q:(Fin (N+1)→InternalMatrix (Fintype.card ι))→ₗ[ℂ](Fin (N+1)→InternalMatrix (Fintype.card ι)),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R (Q H)=H) ∧
          (∀H,‖Q H‖≤C*‖H‖)) ∧
        ‖R-(fun _=>S.M z)‖≤K/((N+1:ℕ):ℝ)+K₀*u := by
  obtain ⟨δ,u₀,K₀,C,hδ,hu₀,hK₀,hC,hbound⟩ := S.conditionR_regularizedM_bounds E hR
  obtain ⟨K,hK,hprofile⟩ := W.eventually_exists_positive_stable_profileDyson L C C hC.le hC.le
  refine ⟨δ,u₀,K,K₀,4*(2+C),hδ,hu₀,hK,hK₀,by positivity,?_⟩
  filter_upwards [hprofile] with N hN
  intro z hz hy u hu
  obtain ⟨hnear,hM,hStable⟩ := hbound z hz hy u ⟨hu.1.le,hu.2⟩
  obtain ⟨R,hR,hpos,hdet,hEq,hQ⟩ := hN (L.regularizedConstant z u) (L.regularizedM z u)
    (S.regularizedM_dyson_mul z hy u hu.1.le) hM hStable
    (L.regularizedConstant_negative_imaginary_posDef hy.le hu.1)
    (L.regularizedM_imaginary_posDef hy.le hu.1)
  refine ⟨R,hR,hpos,hdet,hEq,hQ,?_⟩
  have hconst : ‖(fun _ : Fin (N+1)=>L.regularizedM z u)-(fun _=>S.M z)‖≤K₀*u := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK₀.le hu.1.le)).mpr
    intro i
    exact hnear
  calc
    _ = ‖(R-(fun _=>L.regularizedM z u))+((fun _=>L.regularizedM z u)-(fun _=>S.M z))‖ := by
      congr 1
      abel
    _ ≤ ‖R-(fun _=>L.regularizedM z u)‖+‖(fun _ : Fin (N+1)=>L.regularizedM z u)-(fun _=>S.M z)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hR hconst


end PolynomialWigner
