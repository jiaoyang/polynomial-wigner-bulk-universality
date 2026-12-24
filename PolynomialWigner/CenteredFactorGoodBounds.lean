import PolynomialWigner.CenteredFactorReference
import PolynomialWigner.WignerCoordinateLaw

/-! The deterministic inverse subtraction gives the effective factor degree
on the actual common sharp-minor event, including primitive degree-zero factors. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace FluctuationWord
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P}

 theorem degree_le_length {ι : Type*} [DecidableEq ι] (w : List (Atom ι)) : degree w ≤ w.length := by
  induction w with
  | nil => simp
  | cons b w ih => simp only [degree_cons,List.length_cons]; have hh:=b.degree_le_one; omega

 theorem Factor.degree_le_max_length {ι : Type*} [DecidableEq ι] (f : Factor ι) :
    f.degree ≤ max 1 f.word.length := max_le_max_left _ (degree_le_length _)

 theorem adjustedRawFactor_bound_on_sharpMinorGood
    {p : NCPolynomial k} (hP : P.Realizes p) {E δ Q γ ε : ℝ} {q L : ℕ} {ω : Ω}
    (hω : ω∈sharpMinorGood W P D E δ Q q γ ε (N+1)) (hQ : 0 ≤ Q)
    (z : ℂ) (hz : z.im≠0) (hre : |z.re-E| ≤ δ)
    (him : ((N+1:ℕ):ℝ)^(γ-1) ≤ |z.im|) (hu : |z.im| ≤ 1)
    (hQz : ‖(D.M z)⁻¹‖ ≤ Q)
    (φ : InternalMatrix d →+ ℂ) (K : ℝ) (hK : 0 ≤ K) (hφ : ∀A,‖φ A‖ ≤ K*‖A‖)
    (f : Factor (Fin (N+1))) (hv : ∀b∈f.word,b.Valid)
    (hc : ∀b∈f.word,b.deletedLabels.card ≤ q) (hL : f.word.length ≤ L)
    (hp0 : PrimitiveAtZero f) :
    ‖adjustedRawFactor P D z φ f (W.entryTuple (N+1) ω)‖ ≤
      K*(((d+1:ℝ)*(1+2*Q))^L+2*(d+1:ℝ)^2*Q^2)*
        (((N+1:ℕ):ℝ)^ε/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt |z.im|))^f.degree := by
  let ψ := ((N+1:ℕ):ℝ)^ε/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt |z.im|)
  have hψ : 0 ≤ ψ := by dsimp [ψ]; positivity
  have hbase : 1 ≤ (d+1:ℝ)*(1+2*Q) := by nlinarith [(Nat.cast_nonneg d : (0:ℝ)≤d)]
  by_cases hd : degree f.word=0
  · obtain ⟨S,hS⟩ := hp0 hd
    have hi : f.root∉S := hv (.inverse S f.root) (by simp [hS])
    have hSc : S.card≤q := hc (.inverse S f.root) (by simp [hS])
    have hb := deletedInverseDiagonal_difference_on_sharpMinorGood hP hω z hz hre him hu hQz S hSc f.root hi
    have he : adjustedRawFactor P D z φ f (W.entryTuple (N+1) ω)=
      markedFunctional f.mark φ (P.deletedInverseDiagonal z (fun r=>W.X (N+1) r ω) S f.root-(D.M z)⁻¹) := by
      simp [adjustedRawFactor,rawFactor,factorReference,hd,hS,degree,Atom.degree,
        eval_cons,eval_nil,mul_one,coordinateAtom,W.hermitianMatricesFromEntries_entryTuple,
        actualAtom,map_sub]
    rw [he,norm_markedFunctional]
    apply (hφ _).trans ((mul_le_mul_of_nonneg_left hb hK).trans ?_)
    simp only [Factor.degree,hd,max_eq_left (by omega : 0≤1),pow_one]
    change K*((2*(d+1:ℝ)^2*Q^2)*ψ) ≤ K*(((d+1:ℝ)*(1+2*Q))^L+2*(d+1:ℝ)^2*Q^2)*ψ
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hψ
    apply mul_le_mul_of_nonneg_left _ hK
    exact le_add_of_nonneg_left (pow_nonneg (by positivity) L)
  · have hd1 : 1≤degree f.word := Nat.one_le_iff_ne_zero.mpr hd
    have hb := actualWord_norm_on_sharpMinorGood hω hQ z hre him hu f.word hv hc
    have he : adjustedRawFactor P D z φ f (W.entryTuple (N+1) ω)=
      markedFunctional f.mark φ (eval (actualAtom P z (fun r=>W.X (N+1) r ω)) f.word) := by
      simp [adjustedRawFactor,rawFactor,factorReference,hd,sub_zero,coordinateAtom,
        W.hermitianMatricesFromEntries_entryTuple]
    rw [he,norm_markedFunctional]
    apply (hφ _).trans ((mul_le_mul_of_nonneg_left hb hK).trans ?_)
    simp only [Factor.degree,max_eq_right hd1]
    have hpow := pow_le_pow_right₀ hbase hL
    change K*(((d+1:ℝ)*(1+2*Q))^f.word.length*ψ^(degree f.word)) ≤
      K*(((d+1:ℝ)*(1+2*Q))^L+2*(d+1:ℝ)^2*Q^2)*ψ^(degree f.word)
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hψ _)
    apply mul_le_mul_of_nonneg_left _ hK
    exact hpow.trans (le_add_of_nonneg_right (by positivity))

end FluctuationWord
end PolynomialWigner
