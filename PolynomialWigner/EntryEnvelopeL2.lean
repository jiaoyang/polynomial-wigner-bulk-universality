import PolynomialWigner.FiniteDeletedMinor
import PolynomialWigner.SchurPolynomialGrowth
import PolynomialWigner.SchurL2Bounds

/-! Rough Euclidean bounds for every principal minor, in the original
ambient entry envelope and with no random operator-norm event. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k M N : ℕ}

 theorem l2ActionBound_of_entry_norm_le (A : Matrix (Fin M) (Fin M) ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hA : ∀i j,‖A i j‖ ≤ R) :
    L2ActionBound A ((M:ℝ)*R) := by
  intro x
  have hrow (i : Fin M) : ‖A.mulVec x i‖^2 ≤ (M:ℝ)*R^2*(∑j,‖x j‖^2) := by
    have hnorm : ‖A.mulVec x i‖ ≤ ∑j,‖A i j‖*‖x j‖ := by
      simpa only [Matrix.mulVec,dotProduct,norm_mul] using norm_sum_le (s:=Finset.univ) (fun j=>A i j*x j)
    apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j=>‖A i j‖) (fun j=>‖x j‖)).trans
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    calc
      ∑j,‖A i j‖^2 ≤ ∑_j : Fin M,R^2 := Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2)
      _ = _ := by simp
  apply (Finset.sum_le_sum (fun i _=>hrow i)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

 theorem embeddedInput_l2ActionBound_entryEnvelope
    (x : EntryIndex k N → ℂ) (e : Fin M ↪ Fin N) (r : Fin k) :
    L2ActionBound (embeddedInput (hermitianMatricesFromEntries x) e r)
      ((N:ℝ)*entryNormEnvelope x) := by
  have hR := zero_le_one.trans (entryNormEnvelope_one_le x)
  have hh := l2ActionBound_of_entry_norm_le (embeddedInput (hermitianMatricesFromEntries x) e r)
    (entryNormEnvelope x) hR (fun i j=>hermitianMatricesFromEntries_entry_envelope x r (e i) (e j))
  apply hh.mono (by positivity)
  apply mul_le_mul_of_nonneg_right _ hR
  have hMN : M ≤ N := by simpa using Fintype.card_le_of_injective e e.injective
  exact_mod_cast hMN

 theorem deletedInput_l2ActionBound_entryEnvelope
    (x : EntryIndex k N → ℂ) (S : Finset (Fin N)) (r : Fin k) :
    L2ActionBound (deletedInput (hermitianMatricesFromEntries x) S r)
      ((N:ℝ)*entryNormEnvelope x) :=
  embeddedInput_l2ActionBound_entryEnvelope x (retainedIndex S) r

end PolynomialWigner
