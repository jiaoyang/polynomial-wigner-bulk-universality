import PolynomialWigner.BranchSchurSourceBounds

/-! Uniform source envelopes on a whole spectral rectangle. They retain all
fixed pencil constants, so the subsequent power budget is purely scalar. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

 def Pencil.branchQuadraticScale (P : Pencil k d) (n t m A : ℝ) : ℝ :=
  A*Real.sqrt (P.schurCoefficientEnergyConstant*(n*(d+1:ℝ)*(2*A^2+2*A^2*(m+2)/t)))/n
 def Pencil.branchLinearScale (P : Pencil k d) (n t m A : ℝ) : ℝ :=
  A*Real.sqrt ((∑r,entryEnergy (P.K r))*((d+1:ℝ)*(2*A^2+2*A^2*(m+2)/t)))/Real.sqrt n
 def Pencil.branchDysonScale (P : Pencil k d) (n t m Q A : ℝ) : ℝ :=
  A/Real.sqrt n+P.branchQuadraticScale n t m A+
    ‖P.varianceCLM‖*n⁻¹*(m+1+(d+1:ℝ)^3*(2*Q)*(2*A^2+2*A^2*(m+1)/t))

 theorem Pencil.branchQuadraticScale_nonneg (P : Pencil k d) {n t m A : ℝ}
    (hn : 0≤n) (hA : 0≤A) : 0≤P.branchQuadraticScale n t m A := by
  unfold Pencil.branchQuadraticScale
  positivity
 theorem Pencil.branchLinearScale_nonneg (P : Pencil k d) {n t m A : ℝ}
    (hA : 0≤A) : 0≤P.branchLinearScale n t m A := by
  unfold Pencil.branchLinearScale
  positivity
 theorem Pencil.branchDysonScale_nonneg (P : Pencil k d) {n t m Q A : ℝ}
    (hn : 0≤n) (ht : 0≤t) (hm : 0≤m) (hQ : 0≤Q) (hA : 0≤A) :
    0≤P.branchDysonScale n t m Q A := by
  unfold Pencil.branchDysonScale
  have h := P.branchQuadraticScale_nonneg (t:=t) (m:=m) hn hA
  positivity

namespace WignerInput
variable {N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem SchurConcentrationAt.mono {P : Pencil k d} {z : ℂ} {u v : ℝ} {ω : Ω}
    (h : W.SchurConcentrationAt (N:=N) P z u ω) (huv : u≤v) :
    W.SchurConcentrationAt (N:=N) P z v ω := by
  refine ⟨?_,?_,?_⟩
  · intro i α γ
    exact (h.1 i α γ).trans (div_le_div_of_nonneg_right huv (Real.sqrt_nonneg _))
  · intro i α γ
    exact (h.2.1 i α γ).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right huv (Real.sqrt_nonneg _)) (by positivity))
  · intro i j α γ
    exact (h.2.2 i j α γ).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right huv (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

 theorem schur_sources_uniform_on_branch (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (E η t : ℝ) (ht : 0<t) (htη : t≤η) (ω : Ω)
    (m r Q A : ℝ) (hm : 0≤m) (hr : 0≤r) (hr1 : r≤1) (hQ0 : 0≤Q) (hA : 0≤A)
    (hM : ‖D.M ((E:ℂ)+(η:ℂ)*Complex.I)‖≤m)
    (hQ : ‖(D.M ((E:ℂ)+(η:ℂ)*Complex.I))⁻¹‖≤Q)
    (hbranch : P.entrywiseDysonError D ((E:ℂ)+(η:ℂ)*Complex.I) (fun r=>W.X (N+1) r ω)≤r)
    (hsmall : (d+1:ℝ)^2*r*Q≤1/2)
    (hcon : W.SchurConcentrationAt (N:=N) P ((E:ℂ)+(η:ℂ)*Complex.I) A ω)
    (S : P.SchurRepresentation (fun r=>W.X (N+1) r ω))
    (hSD : L2ActionBound S.D.conjTranspose A) (hSV : L2ActionBound S.V A)
    (T : (i : Fin (N+1))→P.SchurRepresentation (inputMinor (fun r=>W.X (N+1) r ω) i))
    (hTD : ∀i,L2ActionBound (T i).D.conjTranspose A) (hTV : ∀i,L2ActionBound (T i).V A) :
    (∀i,‖P.schurDysonError ((E:ℂ)+(η:ℂ)*Complex.I) (fun r=>W.X (N+1) r ω) i‖≤
      P.branchDysonScale ((N+1:ℕ):ℝ) t m Q A) ∧
    (∀(i : Fin (N+1)) (j : Fin N),‖W.minorLinearSource P ((E:ℂ)+(η:ℂ)*Complex.I) i j ω‖≤
      P.branchLinearScale ((N+1:ℕ):ℝ) t m A) := by
  have hη := ht.trans_le htη
  obtain ⟨he,hl⟩ := W.schur_sources_on_entrywise_branch P hP D E η hη ω m r Q A A A
    hm hr hQ0 hA hM hQ hbranch hsmall hcon S hSD hSV T hTD hTV
  have hrow : 2*A^2+2*A^2*(m+2*r)/η≤2*A^2+2*A^2*(m+2)/t := by
    gcongr
    linarith
  have hrow' : 2*A^2+2*A^2*(m+r)/η≤2*A^2+2*A^2*(m+1)/t := by
    gcongr
  refine ⟨?_,?_⟩
  · intro i
    apply (he i).trans
    unfold Pencil.branchDysonScale Pencil.branchQuadraticScale
    apply add_le_add (add_le_add le_rfl ?_) ?_
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hA
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ P.schurCoefficientEnergyConstant_nonneg
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (by positivity))
        hrow (by positivity) (by positivity)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hrow' (by positivity))
  · intro i j
    apply (hl i j).trans
    unfold Pencil.branchLinearScale
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow (by positivity))
      (Finset.sum_nonneg (fun _ _=>entryEnergy_nonneg _))

end WignerInput
end PolynomialWigner
