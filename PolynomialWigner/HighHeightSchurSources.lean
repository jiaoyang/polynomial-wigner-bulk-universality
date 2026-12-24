import PolynomialWigner.RoughSchurSourceBounds
import PolynomialWigner.EntrywiseSchurImprovement

/-! Quantitative full-entry initialization uses rough operator bounds of the
actual Schur representation, followed by the initialized averaged Dyson branch. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

 def Pencil.highQuadraticScale (P : Pencil k d) (n A : ℝ) : ℝ :=
  A*Real.sqrt (P.schurCoefficientEnergyConstant*(n*(d+1:ℝ)*(4*A)^2))/n
 def Pencil.highLinearScale (P : Pencil k d) (n A : ℝ) : ℝ :=
  A*Real.sqrt ((∑r,entryEnergy (P.K r))*((d+1:ℝ)*(4*A)^2))/Real.sqrt n
 def Pencil.highDysonScale (P : Pencil k d) (n T A : ℝ) : ℝ :=
  A/Real.sqrt n+P.highQuadraticScale n A+
    ‖P.varianceCLM‖*n⁻¹*(4*A+(d+1:ℝ)^3*
      (T+A/Real.sqrt n+P.highQuadraticScale n A+‖P.varianceCLM‖*(4*A))*(4*A)^2)

 theorem Pencil.highQuadraticScale_nonneg (P : Pencil k d) {n A : ℝ}
    (hn : 0≤n) (hA : 0≤A) : 0≤P.highQuadraticScale n A := by
  unfold Pencil.highQuadraticScale
  positivity
 theorem Pencil.highLinearScale_nonneg (P : Pencil k d) {n A : ℝ}
    (hA : 0≤A) : 0≤P.highLinearScale n A := by
  unfold Pencil.highLinearScale
  positivity
 theorem Pencil.highDysonScale_nonneg (P : Pencil k d) {n T A : ℝ}
    (hn : 0≤n) (hT : 0≤T) (hA : 0≤A) : 0≤P.highDysonScale n T A := by
  unfold Pencil.highDysonScale
  have h := P.highQuadraticScale_nonneg hn hA
  positivity

namespace Pencil.SchurRepresentation
variable {N : ℕ} {P : Pencil k d} {X : Fin k→Matrix (Fin N) (Fin N) ℂ}

 theorem inverse_l2_bound_highHeight (S : P.SchurRepresentation X)
    (E H A : ℝ) (hH : 0<H) (hA : 0≤A) (hAH : A≤H)
    (hD : L2ActionBound S.D A) (hV : L2ActionBound S.V A) :
    L2ActionBound (P.evaluate ((E:ℂ)+(H:ℂ)*Complex.I) X)⁻¹ (4*A) := by
  apply (S.inverse_l2_bound_allHeight E H A A hH hA hA hD hV).mono (by positivity)
  have hdiv : A^2/H≤A := (div_le_iff₀ hH).mpr (by nlinarith [mul_le_mul_of_nonneg_left hAH hA])
  linarith
end Pencil.SchurRepresentation

namespace WignerInput
variable {N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem schur_sources_highHeight (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (E H A T0 : ℝ) (hH : 0<H) (hA : 0≤A) (hAH : A≤H) (ω : Ω)
    (hconstant : ‖P.constant ((E:ℂ)+(H:ℂ)*Complex.I)‖≤T0)
    (hcon : W.SchurConcentrationAt (N:=N) P ((E:ℂ)+(H:ℂ)*Complex.I) A ω)
    (S : P.SchurRepresentation (fun r=>W.X (N+1) r ω))
    (hSD : L2ActionBound S.D A) (hSV : L2ActionBound S.V A)
    (T : (i : Fin (N+1))→P.SchurRepresentation (inputMinor (fun r=>W.X (N+1) r ω) i))
    (hTD : ∀i,L2ActionBound (T i).D A) (hTV : ∀i,L2ActionBound (T i).V A) :
    (∀i,‖P.schurDysonError ((E:ℂ)+(H:ℂ)*Complex.I) (fun r=>W.X (N+1) r ω) i‖≤
      P.highDysonScale ((N+1:ℕ):ℝ) T0 A) ∧
    (∀(i : Fin (N+1)) (j : Fin N),‖W.minorLinearSource P ((E:ℂ)+(H:ℂ)*Complex.I) i j ω‖≤
      P.highLinearScale ((N+1:ℕ):ℝ) A) := by
  have hfull := S.inverse_l2_bound_highHeight E H A hH hA hAH hSD hSV
  have hminor i := (T i).inverse_l2_bound_highHeight E H A hH hA hAH (hTD i) (hTV i)
  have hqu (i : Fin (N+1)) : ‖W.minorSelfEnergyFluctuation P ((E:ℂ)+(H:ℂ)*Complex.I) i ω‖≤
      P.highQuadraticScale ((N+1:ℕ):ℝ) A := by
    apply (hcon.quadratic_bound_of_action W hA (4*A) (by positivity) i (hminor i)).trans
    unfold Pencil.highQuadraticScale
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ P.schurCoefficientEnergyConstant_nonneg
    gcongr
    exact_mod_cast Nat.le_succ N
  refine ⟨?_,?_⟩
  · intro i
    apply (W.schurDysonError_rough_bound P hP _ (by simpa using hH.ne') ω
      (4*A) (A/Real.sqrt ((N+1:ℕ):ℝ)) (P.highQuadraticScale ((N+1:ℕ):ℝ) A)
      (by positivity) (by positivity) (P.highQuadraticScale_nonneg (by positivity) hA)
      hfull i (hminor i) (hcon.diagonal_bound W hA i) (hqu i)).trans
    unfold Pencil.highDysonScale
    gcongr
  · intro i j
    exact hcon.linear_bound_of_action W hA (4*A) i (hminor i) j

end WignerInput
end PolynomialWigner
