import PolynomialWigner.SummedEntryRemainder

/-! Quantitative removal of averaged remainders after summing all entry blocks. -/
noncomputable section
open Filter
namespace PolynomialWigner

/-- The localized remainder remains negligible after all `O(N²)` actual
coordinate contributions are summed. Rough moment growth can depend on the
fixed truncation order; its exponent is independent of N. -/
theorem summed_localized_remainder_arbitrarily_small (k a b D : ℕ) (A A' B Q : ℝ)
    (C H δ R : ℕ → ℝ) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (_hC : ∀ N, 0 ≤ C N) (_hH : ∀ N, 0 ≤ H N)
    (hgrowth : ∀ N, 0 < N → C N ≤ A*(N : ℝ)^a)
    (hm : ∀ᶠ N in atTop, H N ≤ A'*(N : ℝ)^(2*b))
    (hp : ∀ p : ℕ, ∀ᶠ N in atTop, δ N ≤ ((N : ℝ)^p)⁻¹)
    (hrem : ∀ᶠ N in atTop, R N ≤ (2*k*N^2 : ℕ)*
      (C N*(Real.sqrt N)⁻¹^(2*(a+D+3)+2)*B + Real.sqrt (H N)*Real.sqrt (δ N)*Q)) :
    ∀ᶠ N in atTop, R N ≤ ((N : ℝ)^D)⁻¹ := by
  let c := fun N => ((2*k*N^2 : ℕ) : ℝ)
  apply localized_remainder_arbitrarily_small (a+2) (b+2) D ((2*k : ℕ)*A)
    (((2*k : ℕ) : ℝ)^2*A') B Q (fun N => c N*C N) (fun N => (c N)^2*H N) δ R
    (by positivity) (by positivity) hB hQ
  · intro N hN
    calc
      c N*C N ≤ c N*(A*(N : ℝ)^a) := mul_le_mul_of_nonneg_left (hgrowth N hN) (by positivity)
      _ = _ := by dsimp [c]; push_cast; rw [pow_add]; ring
  · filter_upwards [hm] with N hN
    calc
      c N^2*H N ≤ c N^2*(A'*(N : ℝ)^(2*b)) := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
      _ = _ := by
        dsimp [c]
        push_cast
        rw [show 2*(b+2)=2*b+4 by omega,pow_add]
        ring
  · exact hp
  · filter_upwards [hrem] with N hN
    apply hN.trans_eq
    dsimp only [c]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [show 2*(a+2+D+1)+2=2*(a+D+3)+2 by omega]
    ring

end PolynomialWigner
