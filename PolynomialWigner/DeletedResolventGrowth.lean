import PolynomialWigner.PaddedMinorResolvent

/-! Uniform polynomial bounds for every deleted resolvent block and its
inverse diagonal. All constants are chosen before the deleted set. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

theorem Pencil.deletedResolvent_uniform_growth (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℕ → ℂ) (hz : ∀ N, (z N).im ≠ 0)
    (hG : UniformEntryBound k (fun N => Fin (d+1) × Fin N)
      (fun N => Fin (d+1) × Fin N)
      (fun N x => (P.evaluate (z N) (hermitianMatricesFromEntries x))⁻¹)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ N, 0 < N → ∀ x S i j,
      ‖P.deletedResolvent (z N) (hermitianMatricesFromEntries x) S i j‖ ≤
        C * scaledEntryEnvelope N x ^ m := by
  obtain ⟨C, hC, m, hb⟩ := hG
  refine ⟨C, hC, m, ?_⟩
  intro N hN x S i j
  by_cases hi : i ∉ S
  · by_cases hj : j ∉ S
    · rw [P.deletedResolvent_eq_masked hP (z N) (hz N) S x i j hi hj]
      apply (Matrix.norm_le_iff (mul_nonneg hC (pow_nonneg
        (zero_le_one.trans (scaledEntryEnvelope_one_le hN x)) _))).mpr
      intro a b
      apply (hb N hN (maskDeletedEntries S x) (a,i) (b,j)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply pow_le_pow_left₀
        (zero_le_one.trans (scaledEntryEnvelope_one_le hN _))
      exact mul_le_mul_of_nonneg_left (entryNormEnvelope_maskDeletedEntries_le S x)
        (Nat.cast_nonneg N)
    · simp only [Pencil.deletedResolvent, dif_pos hi, dif_neg hj, norm_zero]
      exact mul_nonneg hC (pow_nonneg (zero_le_one.trans (scaledEntryEnvelope_one_le hN x)) _)
  · simp only [Pencil.deletedResolvent, dif_neg hi, norm_zero]
    exact mul_nonneg hC (pow_nonneg (zero_le_one.trans (scaledEntryEnvelope_one_le hN x)) _)

theorem Pencil.physicalRandomPart_norm_le_envelope (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (R : ℝ)
    (hX : ∀ r i j, ‖X r i j‖ ≤ R) (i j : Fin N) :
    ‖P.physicalRandomPart X i j‖ ≤ (∑ r, ‖P.K r‖) * R := by
  apply (norm_sum_le _ _).trans
  calc
    (∑ r, ‖X r i j • P.K r‖) ≤ ∑ r, R * ‖P.K r‖ := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hX r i j) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem Pencil.actualSchurComplement_rough_norm (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (i : Fin (N+1))
    (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hX : ∀ r j l, ‖X r j l‖ ≤ R)
    (hG : ∀ j l, ‖P.physicalResolvent z (inputMinor X i) j l‖ ≤ B) :
    ‖P.actualSchurComplement z X i‖ ≤ ‖P.constant z‖ + (∑ r, ‖P.K r‖)*R +
      (N:ℝ)^2 * (d+1:ℝ)^2 * ((∑ r, ‖P.K r‖)*R)^2 * B := by
  have hK : 0 ≤ ∑ r, ‖P.K r‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact (norm_sub_le _ _).trans (add_le_add_left
      (P.physicalRandomPart_norm_le_envelope X R hX i i) _)
  · unfold Pencil.minorSelfEnergy minorQuadraticForm
    apply (norm_sum_le _ _).trans
    calc
      (∑ j, ‖∑ l, P.physicalRandomPart X i (i.succAbove j) *
        P.physicalResolvent z (inputMinor X i) j l * P.physicalRandomPart X (i.succAbove l) i‖)
        ≤ ∑ _j : Fin N, ∑ _l : Fin N,
          (d+1:ℝ)^2 * ((∑ r, ‖P.K r‖)*R)^2 * B := by
        apply Finset.sum_le_sum
        intro j _
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro l _
        apply (internalMatrix_norm_mul_le _ _).trans
        apply (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity))
          (norm_nonneg _)).trans
        have h₁ := P.physicalRandomPart_norm_le_envelope X R hX i (i.succAbove j)
        have h₂ := P.physicalRandomPart_norm_le_envelope X R hX (i.succAbove l) i
        calc
          _ ≤ (d+1:ℝ)*((d+1:ℝ)*((∑r,‖P.K r‖)*R)*B)*((∑r,‖P.K r‖)*R) := by
            gcongr
            exact hG j l
          _ = _ := by ring
      _ = _ := by simp; ring

theorem Pencil.minorResolvent_eq_deletedSingleton (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (i : Fin (N+1)) (j l : Fin N) :
    P.physicalResolvent z (inputMinor X i) j l =
      P.deletedResolvent z X {i} (i.succAbove j) (i.succAbove l) := by
  symm
  exact P.deletedResolvent_eq_embedded z X {i} i.succAboveEmb
    (by ext a; simp [Fin.range_succAbove]) j l

/-- The constants in this deterministic transfer are unchanged when `z`
varies in any spectral family with a common full-inverse bound. -/
theorem Pencil.deletedResolvent_growth_of_inverse_bound (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (hN : 0 < N) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hG : ∀ x a b, ‖(P.evaluate z (hermitianMatricesFromEntries x))⁻¹ a b‖ ≤
      C * scaledEntryEnvelope N x ^ m) (x : EntryIndex k N → ℂ)
    (S : Finset (Fin N)) (i j : Fin N) :
    ‖P.deletedResolvent z (hermitianMatricesFromEntries x) S i j‖ ≤
      C * scaledEntryEnvelope N x ^ m := by
  have hpos : 0 ≤ C * scaledEntryEnvelope N x ^ m :=
    mul_nonneg hC (pow_nonneg (zero_le_one.trans (scaledEntryEnvelope_one_le hN x)) _)
  by_cases hi : i ∉ S
  · by_cases hj : j ∉ S
    · rw [P.deletedResolvent_eq_masked hP z hz S x i j hi hj]
      apply (Matrix.norm_le_iff hpos).mpr
      intro a b
      apply (hG (maskDeletedEntries S x) (a,i) (b,j)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply pow_le_pow_left₀ (zero_le_one.trans (scaledEntryEnvelope_one_le hN _))
      exact mul_le_mul_of_nonneg_left (entryNormEnvelope_maskDeletedEntries_le S x)
        (Nat.cast_nonneg N)
    · simpa [Pencil.deletedResolvent, hi, hj] using hpos
  · simpa [Pencil.deletedResolvent, hi] using hpos

theorem schurRough_majorant_le_power (E n D K C Z : ℝ) (m s : ℕ)
    (hE : 1 ≤ E) (hn : 0 ≤ n) (hnE : n ≤ E) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hZ : 0 ≤ Z) :
    Z*E^s + K*E + n^2*D^2*(K*E)^2*(C*E^m) ≤
      (Z+K+D^2*K^2*C)*E^(s+m+4) := by
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hlast : n^2*D^2*(K*E)^2*(C*E^m) ≤ D^2*K^2*C*E^(m+4) := by
    calc
      _ ≤ E^2*D^2*(K*E)^2*(C*E^m) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC (pow_nonneg hE0 _))
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hnE 2) (sq_nonneg _)
      _ = _ := by simp only [pow_add]; ring
  have hp₁ : Z*E^s ≤ Z*E^(s+m+4) := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hE (by omega)) hZ
  have hp₂ : K*E ≤ K*E^(s+m+4) := mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_right₀ hE (show 1 ≤ s+m+4 by omega)) hK
  have hp₃ : D^2*K^2*C*E^(m+4) ≤ D^2*K^2*C*E^(s+m+4) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (by omega)) (by positivity)
  calc
    _ ≤ Z*E^(s+m+4)+K*E^(s+m+4)+D^2*K^2*C*E^(s+m+4) :=
      add_le_add (add_le_add hp₁ hp₂) (hlast.trans hp₃)
    _ = _ := by ring

end PolynomialWigner
