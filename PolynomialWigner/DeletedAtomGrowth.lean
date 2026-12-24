import PolynomialWigner.DeletedResolventGrowth

/-! Polynomial growth of the actual fluctuation atoms, uniform in all finite
deleted sets and all spectral parameters satisfying the displayed bounds. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

theorem Pencil.deletedInverseDiagonal_growth_of_inverse_bound (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (hN : 0 < N) (C Z : ℝ) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (m s : ℕ)
    (hG : ∀ x a b, ‖(P.evaluate z (hermitianMatricesFromEntries x))⁻¹ a b‖ ≤
      C * scaledEntryEnvelope N x ^ m)
    (hconst : ‖P.constant z‖ ≤ Z*(N:ℝ)^s)
    (x : EntryIndex k N → ℂ) (S : Finset (Fin N)) (i : Fin N) :
    ‖P.deletedInverseDiagonal z (hermitianMatricesFromEntries x) S i‖ ≤
      (Z+(∑r,‖P.K r‖)+(d+1:ℝ)^2*(∑r,‖P.K r‖)^2*C)*
        scaledEntryEnvelope N x ^ (s+m+4) := by
  have hK : 0 ≤ ∑r,‖P.K r‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hE := scaledEntryEnvelope_one_le hN x
  have hE0 := zero_le_one.trans hE
  by_cases hi : i ∉ S
  · cases N with
    | zero => omega
    | succ n =>
      let E := scaledEntryEnvelope (n+1) x
      have hmask : scaledEntryEnvelope (n+1) (maskDeletedEntries S x) ≤ E :=
        mul_le_mul_of_nonneg_left (entryNormEnvelope_maskDeletedEntries_le S x)
          (Nat.cast_nonneg _)
      have henv : entryNormEnvelope x ≤ E := by
        exact le_mul_of_one_le_left (zero_le_one.trans (entryNormEnvelope_one_le x))
          (by exact_mod_cast Nat.succ_pos n)
      have hx : ∀ r j l, ‖hermitianMatricesFromEntries (maskDeletedEntries S x) r j l‖ ≤ E :=
        fun r j l => (hermitianMatricesFromEntries_entry_envelope _ r j l).trans
          ((entryNormEnvelope_maskDeletedEntries_le S x).trans henv)
      have hminor (j l : Fin n) :
          ‖P.physicalResolvent z (inputMinor (hermitianMatricesFromEntries (maskDeletedEntries S x)) i) j l‖ ≤
            C*E^m := by
        rw [P.minorResolvent_eq_deletedSingleton]
        apply (P.deletedResolvent_growth_of_inverse_bound hP z hz hN C hC m hG
          (maskDeletedEntries S x) {i} (i.succAbove j) (i.succAbove l)).trans
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (zero_le_one.trans (scaledEntryEnvelope_one_le hN _)) hmask m) hC
      unfold Pencil.deletedInverseDiagonal
      rw [P.deletedResolvent_eq_masked hP z hz S x i i hi hi,
        ← P.actualSchurComplement_eq_diagonal_inv hP z hz _
          (hermitianMatricesFromEntries_hermitian _) i]
      apply (P.actualSchurComplement_rough_norm z _ i E (C*E^m) hE0
        (mul_nonneg hC (pow_nonneg hE0 _)) hx hminor).trans
      have hc : ‖P.constant z‖ ≤ Z*E^s := hconst.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (natCast_le_scaledEntryEnvelope x) s) hZ)
      apply (add_le_add_right (add_le_add_right hc _) _).trans
      exact schurRough_majorant_le_power E n (d+1) (∑r,‖P.K r‖) C Z m s hE
        (Nat.cast_nonneg _) ((by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ n+1).trans
          (by simpa using natCast_le_scaledEntryEnvelope x)) hK hC hZ
  · simp only [Pencil.deletedInverseDiagonal, Pencil.deletedResolvent, dif_neg hi,
      Matrix.inv_zero, norm_zero]
    positivity

namespace FluctuationWord

def atomGrowthConstant (P : Pencil k d) (C Z : ℝ) : ℝ :=
  C+Z+(∑r,‖P.K r‖)+(d+1:ℝ)^2*(∑r,‖P.K r‖)^2*C

theorem atomGrowthConstant_nonneg (P : Pencil k d) {C Z : ℝ} (hC : 0 ≤ C) (hZ : 0 ≤ Z) :
    0 ≤ atomGrowthConstant P C Z := by
  have hK : 0 ≤ ∑r,‖P.K r‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  unfold atomGrowthConstant
  positivity

/-- No constant or exponent depends on the deleted labels or atom endpoints. -/
theorem coordinateAtom_growth_of_inverse_bound (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (hN : 0 < N) (C Z : ℝ) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (m s : ℕ)
    (hG : ∀ x a b, ‖(P.evaluate z (hermitianMatricesFromEntries x))⁻¹ a b‖ ≤
      C * scaledEntryEnvelope N x ^ m)
    (hconst : ‖P.constant z‖ ≤ Z*(N:ℝ)^s)
    (x : EntryIndex k N → ℂ) (b : Atom (Fin N)) :
    ‖coordinateAtom P z b x‖ ≤ atomGrowthConstant P C Z *
      scaledEntryEnvelope N x ^ (s+m+4) := by
  have hE := scaledEntryEnvelope_one_le hN x
  have hK : 0 ≤ ∑r,‖P.K r‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  cases b with
  | inverse S i =>
    apply (P.deletedInverseDiagonal_growth_of_inverse_bound hP z hz hN C Z hC hZ m s hG hconst x S i).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hE) _)
    dsimp [atomGrowthConstant]
    linarith
  | off S i j =>
    apply (P.deletedResolvent_growth_of_inverse_bound hP z hz hN C hC m hG x S i j).trans
    apply mul_le_mul _ (pow_le_pow_right₀ hE (by omega))
      (pow_nonneg (zero_le_one.trans hE) _)
      (atomGrowthConstant_nonneg P hC hZ)
    dsimp [atomGrowthConstant]
    have hp : 0 ≤ (d+1:ℝ)^2*(∑r,‖P.K r‖)^2*C := by positivity
    linarith

end FluctuationWord
end PolynomialWigner
