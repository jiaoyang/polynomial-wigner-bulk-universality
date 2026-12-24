import PolynomialWigner_Paper.Dual
import PolynomialWigner_Paper.Generic

/-! Lemma 3.7 with the same operator norm as PairTargets. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1500000
variable {k d : ℕ} {P : Pencil k d} {D : DysonData P} {E r h C L : ℝ}

structure TwoPoint (D : DysonData P) (E r h K : ℝ) : Prop where
  valid : ValidStrip D E r h
  positive : 0 < K
  inverse : ∀ z w, InBand E r h z w → ∀ T, op T ≤
    (if 0 < z.im*w.im then K else K / (|z.im| + |w.im|)) *
      op (P.stability (D.M z) (D.M w) T)
  regular : ∀ z w, InBand E r h z w → ∀ A T, trace (hermitianImag (dysonBoundaryValue D z.re) * A) = 0 →
    IsSolution D z w A T → op T ≤ K * op A
  dual : ∀ z w, InBand E r h z w → Function.Bijective (transposeB P (D.M z) (D.M w)) ∧
    ∀ X T, trace (hermitianImag (dysonBoundaryValue D z.re) * X) = 0 →
      transposeB P (D.M z) (D.M w) T = X → op T ≤ K * op X
  traceBound : ∀ z w, InBand E r h z w → ∀ T, op T ≤
    K * (op (P.stability (D.M z) (D.M w) T) + ‖trace (distinguished d * T)‖)
  identity : ∀ z w, InBand E r h z w → ∀ A T, IsSolution D z w A T →
    trace (distinguished d * T) = trace (A * divided D z w)

theorem liftEstimate {T A : InternalMatrix d} {K : ℝ} (ht : ‖T‖ ≤ C * ‖A‖)
    (hk : blockConstant d * C ≤ K) (hp : 0 ≤ K) : op T ≤ K * op A := by
  refine (op_le_max T).trans ((mul_le_mul_of_nonneg_left ht blockConstant_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul hk (max_le_op A) (norm_nonneg _) hp

theorem assembleTwoPoint (H : UniformControl D E r h C L)
    (ha : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ D.M z) :
    ∃ K, TwoPoint D E r h K := by
  let a := blockConstant d * L
  let b := blockConstant d * mixedConstant P C L
  let c := blockConstant d * regularConstant d C L
  let e := blockConstant d * dualConstant P C L
  let K := max 1 (max (max a b) (max c e))
  have hp : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hk : max (max a b) (max c e) ≤ K := le_max_right _ _
  have h₁ : a ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have h₂ : b ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have h₃ : c ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have h₄ : e ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  refine ⟨K,⟨H.radius,H.height,H.small,H.regular,?_⟩,hp,?_,?_,?_,?_,?_⟩
  · intro z w hre hx hz hw hs ht
    exact stableBijective (signedInverse H ⟨hre,hx,hz,hw,hs,ht⟩ (ha w hw))
  · intro z w hzw T
    have ht := (signedInverse H hzw (ha w hzw.right)).norm_le T
    split_ifs at ht ⊢
    · exact liftEstimate ht h₁ hp.le
    · apply liftEstimate ht _ (by positivity)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h₂ (by positivity)
  · intro z w hzw A T hA hs
    exact liftEstimate (signedRegular H hzw (ha w hzw.right) A T hA hs) h₃ hp.le
  · intro z w hzw
    exact ⟨dualBijective _ _ (stableBijective (signedInverse H hzw.swap (ha z hzw.left))),
      fun X T hr hs => liftEstimate (regularDual H hzw (ha z hzw.left) X T hr hs) h₄ hp.le⟩
  · intro z w hzw T
    refine (op_le_max T).trans
      ((mul_le_mul_of_nonneg_left (upToTrace H hzw T) blockConstant_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul h₁ (add_le_add (max_le_op _) le_rfl) (by positivity) hp.le
  · intro z w hzw A T hs
    exact traceIdentity D z w hzw.left hzw.right (ha w hzw.right) A T hs

theorem twoPoint {p : NCPolynomial k} (L : Realization p) (hp : SelfAdjointPolynomial p)
    (E : ℝ) (b : BoundaryData (Fintype.card (Fin L.d)))
    (hr : PaperRegular (branch L hp) E b) :
    ∃ r h K, TwoPoint (branch L hp) E r h K := by
  let S := L.S.fockSchurRealization hp
  obtain ⟨r,h,C,L',hc⟩ := uniformControl hr S.upperHolomorphic S.imaginary_posSemidef
  exact ⟨r,h,assembleTwoPoint hc (fun z hz => (S.analyticAt_M z hz).differentiableAt)⟩

#print axioms twoPoint
end PolynomialWigner.Paper45
