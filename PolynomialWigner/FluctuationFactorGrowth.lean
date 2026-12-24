import PolynomialWigner.CenteredFactorReference
import PolynomialWigner.DeletedAtomMoments

/-! Measurable resolvent factors and common polynomial envelope bounds for
arbitrary fixed-length words. Integrability is obtained from Wigner moments. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local instance fluctuationFactorGrowthMeasurableMatrix {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
local instance fluctuationFactorGrowthBorelMatrix {m n : Type*} [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))
namespace FluctuationWord
variable {k d N : ℕ}

theorem measurable_coordinateWord (P : Pencil k d) (z : ℂ) (w : List (Atom (Fin N))) :
    Measurable (fun x=>eval (fun b=>coordinateAtom P z b x) w) := by
  induction w with
  | nil => simp only [eval_nil]; exact measurable_const
  | cons b w ih =>
    simp only [eval_cons]
    exact (measurable_coordinateAtom P z b).mul ih

theorem measurable_rawFactor (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (hφ : Measurable φ) (f : Factor (Fin (N+1))) : Measurable (rawFactor P z φ f) := by
  have hh := hφ.comp (measurable_coordinateWord P z f.word)
  change Measurable (fun x=>conjugateChoice f.mark (φ (eval (fun b=>coordinateAtom P z b x) f.word)))
  cases f.mark
  · simpa only [conjugateChoice,Bool.false_eq_true,if_false] using hh
  · simpa only [conjugateChoice,if_true] using (continuous_star.measurable.comp hh)

theorem measurable_adjustedRawFactor (P : Pencil k d) (D : DysonData P) (z : ℂ)
    (φ : InternalMatrix d →+ ℂ) (hφ : Measurable φ) (f : Factor (Fin (N+1))) :
    Measurable (adjustedRawFactor P D z φ f) :=
  (measurable_rawFactor P z φ hφ f).sub measurable_const

theorem coordinateWord_growth (P : Pencil k d) (z : ℂ) (hN : 0<N)
    (A : ℝ) (hA : 0≤A) (m L : ℕ)
    (hAtom : ∀x b,‖coordinateAtom P z b x‖ ≤ A*scaledEntryEnvelope N x^m)
    (w : List (Atom (Fin N))) (hL : w.length≤L) (x : EntryIndex k N→ℂ) :
    ‖eval (fun b=>coordinateAtom P z b x) w‖ ≤
      ((d+1:ℝ)*(1+A))^L*scaledEntryEnvelope N x^(m*L) := by
  have hE := scaledEntryEnvelope_one_le hN x
  have hbase : 1≤(d+1:ℝ)*(1+A) := by nlinarith [(Nat.cast_nonneg d : (0:ℝ)≤d)]
  have hh := norm_eval_le_degree (fun b=>coordinateAtom P z b x) w
    ((1+A)*scaledEntryEnvelope N x^m) 1 (by positivity) (by norm_num)
    (fun b _=>by simpa only [one_pow,mul_one] using
      (hAtom x b).trans (mul_le_mul_of_nonneg_right (by linarith : A≤1+A) (by positivity)))
  simp only [one_pow,mul_one] at hh
  apply hh.trans
  calc
    ((d+1:ℝ)*((1+A)*scaledEntryEnvelope N x^m))^w.length =
      ((d+1:ℝ)*(1+A))^w.length*scaledEntryEnvelope N x^(m*w.length) := by rw [←mul_assoc,mul_pow,pow_mul]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hbase hL)
      (pow_le_pow_right₀ hE (Nat.mul_le_mul_left m hL)) (by positivity) (by positivity)

theorem factorReference_norm_le (D : DysonData (P : Pencil k d)) (z : ℂ)
    (φ : InternalMatrix d →+ ℂ) (K Q : ℝ) (hK : 0≤K) (hQ : 0≤Q)
    (hφ : ∀A,‖φ A‖ ≤ K*‖A‖) (hQz : ‖(D.M z)⁻¹‖≤Q)
    (f : Factor (Fin (N+1))) : ‖factorReference D z φ f‖≤K*Q := by
  unfold factorReference
  split_ifs
  · rw [norm_markedFunctional]
    exact (hφ _).trans (mul_le_mul_of_nonneg_left hQz hK)
  · simpa using mul_nonneg hK hQ

theorem adjustedRawFactor_growth (P : Pencil k d) (D : DysonData P) (z : ℂ)
    (A K Q : ℝ) (hA : 0≤A) (hK : 0≤K) (hQ : 0≤Q) (m L : ℕ)
    (hAtom : ∀x b,‖coordinateAtom P z b x‖ ≤ A*scaledEntryEnvelope (N+1) x^m)
    (φ : InternalMatrix d →+ ℂ) (hφ : ∀A,‖φ A‖ ≤ K*‖A‖) (hQz : ‖(D.M z)⁻¹‖≤Q)
    (f : Factor (Fin (N+1))) (hL : f.word.length≤L) (x : EntryIndex k (N+1)→ℂ) :
    ‖adjustedRawFactor P D z φ f x‖ ≤
      (K*(((d+1:ℝ)*(1+A))^L+Q))*scaledEntryEnvelope (N+1) x^(m*L) := by
  have hE := scaledEntryEnvelope_one_le (Nat.succ_pos N) x
  have hp : 1≤scaledEntryEnvelope (N+1) x^(m*L) := one_le_pow₀ hE
  have hraw : ‖rawFactor P z φ f x‖ ≤ K*(((d+1:ℝ)*(1+A))^L*scaledEntryEnvelope (N+1) x^(m*L)) := by
    rw [rawFactor,norm_markedFunctional]
    exact (hφ _).trans (mul_le_mul_of_nonneg_left
      (coordinateWord_growth P z (Nat.succ_pos N) A hA m L hAtom f.word hL x) hK)
  exact (norm_sub_le _ _).trans ((add_le_add hraw
    (factorReference_norm_le D z φ K Q hK hQ hφ hQz f)).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hK hQ)]))

end FluctuationWord
end PolynomialWigner
