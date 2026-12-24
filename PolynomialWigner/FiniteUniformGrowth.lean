import PolynomialWigner.UniformSchurGrowth

/-! A single size-uniform rough bound for a finite deterministic family. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

 theorem uniformEntryBound_finite_family {k : ℕ} {ι : Type*} [Fintype ι]
    {I J : ℕ → Type*}
    (A : ι → ∀ N,(EntryIndex k N → ℂ) → Matrix (I N) (J N) ℂ)
    (hA : ∀ i,UniformEntryBound k I J (A i)) :
    ∃ C : ℝ,0≤C ∧ ∃ r : ℕ,∀ i N,0<N → ∀ x a b,
      ‖A i N x a b‖≤C*((N:ℝ)*entryNormEnvelope x)^r := by
  classical
  choose C hC r hr using hA
  refine ⟨∑ i,C i,Finset.sum_nonneg (fun i _=>hC i),∑ i,r i,?_⟩
  intro i N hN x a b
  apply (hr i N hN x a b).trans
  apply mul_le_mul
  · exact Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>hC j) (Finset.mem_univ i)
  · exact pow_le_pow_right₀ (scaledEntryEnvelope_one_le hN x)
      (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i))
  · exact pow_nonneg (le_trans (by norm_num) (scaledEntryEnvelope_one_le hN x)) _
  · exact Finset.sum_nonneg (fun j _=>hC j)

end PolynomialWigner
