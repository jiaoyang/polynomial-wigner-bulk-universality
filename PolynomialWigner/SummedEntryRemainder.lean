import PolynomialWigner.LocalizedEntryRemainder

/-! Summation over all entry blocks and arbitrarily small polynomial tails. -/
noncomputable section
open scoped BigOperators
open Filter
namespace PolynomialWigner

/-- The number of independent complex blocks is at most `k N²`. -/
theorem card_entryIndex_le (k N : ℕ) : Fintype.card (EntryIndex k N) ≤ k*N^2 := by
  rw [Fintype.card_prod,Fintype.card_fin,pow_two]
  have h := Fintype.card_subtype_le (fun p : Fin N × Fin N => p.1 ≤ p.2)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc] using Nat.mul_le_mul_left k h

/-- At most two scalar coordinates per block retain the `O(N²)` total count. -/
theorem card_entryCoordinates_le (k N : ℕ) :
    Fintype.card (EntryIndex k N × Bool) ≤ 2*k*N^2 := by
  rw [Fintype.card_prod,Fintype.card_bool]
  nlinarith [card_entryIndex_le k N]

/-- Summing entrywise remainders costs only the actual number of coordinates. -/
theorem norm_sum_entry_remainders_le {k N : ℕ}
    (R : EntryIndex k N × Bool → ℂ) (A : ℝ) (hA : 0 ≤ A) (hR : ∀ v, ‖R v‖ ≤ A) :
    ‖∑ v, R v‖ ≤ (2*k*N^2 : ℕ) * A := by
  apply (norm_sum_le _ _).trans
  calc
    (∑ v, ‖R v‖) ≤ ∑ _v : EntryIndex k N × Bool, A := Finset.sum_le_sum (fun v _ => hR v)
    _ = (Fintype.card (EntryIndex k N × Bool) : ℝ)*A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_entryCoordinates_le k N) hA

/-- Summing the quantitative Taylor remainder over every entry and coordinate
still allows arbitrary polynomial smallness. The truncation order is explicit. -/
theorem summed_entry_remainders_arbitrarily_small (k a D : ℕ) (A B : ℝ) (C : ℕ → ℝ)
    (R : (N : ℕ) → EntryIndex k N × Bool → ℂ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : ∀ N, 0 ≤ C N)
    (hgrowth : ∀ N, 0 < N → C N ≤ A*(N : ℝ)^a)
    (hrem : ∀ N, 0 < N → ∀ v, ‖R N v‖ ≤
      C N * (Real.sqrt N)⁻¹^(2*(a+D+2)+2) * B) :
    ∀ᶠ N in atTop, ‖∑ v, R N v‖ ≤ ((N : ℝ)^D)⁻¹ := by
  apply arbitrarily_small_entry_remainder (a+2) D ((2*k : ℕ)*A) B
    (fun N => (2*k*N^2 : ℕ)*C N) (fun N => ‖∑ v, R N v‖)
    (by positivity) hB
  · intro N hN
    calc
      (2*k*N^2 : ℕ)*C N ≤ (2*k*N^2 : ℕ)*(A*(N : ℝ)^a) :=
        mul_le_mul_of_nonneg_left (hgrowth N hN) (Nat.cast_nonneg _)
      _ = _ := by push_cast; rw [pow_add]; ring
  · intro N hN
    apply (norm_sum_entry_remainders_le (R N)
      (C N*(Real.sqrt N)⁻¹^(2*(a+D+2)+2)*B)
        (mul_nonneg (mul_nonneg (hC N) (by positivity)) hB) (hrem N hN)).trans_eq
    rw [show 2*(a+2+D)+2=2*(a+D+2)+2 by omega]
    ring

/-- A square-root probability factor defeats any fixed polynomial second
moment, even when its exponent depends on the chosen truncation order. -/
theorem sqrt_moment_probability_arbitrarily_small (b D : ℕ) (A Q : ℝ)
    (H δ : ℕ → ℝ) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hm : ∀ᶠ N in atTop, H N ≤ A*(N : ℝ)^(2*b))
    (hp : ∀ p : ℕ, ∀ᶠ N in atTop, δ N ≤ ((N : ℝ)^p)⁻¹) :
    ∀ᶠ N in atTop, Real.sqrt (H N)*Real.sqrt (δ N)*Q ≤ ((N : ℝ)^D)⁻¹ := by
  have hlarge : ∀ᶠ N : ℕ in atTop, Real.sqrt A*Q ≤ (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Real.sqrt A*Q))
  filter_upwards [hm,hp (2*(b+D+1)),hlarge,eventually_ge_atTop 1] with N hmN hpN hl hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    Real.sqrt (H N)*Real.sqrt (δ N)*Q ≤
        Real.sqrt (A*(N : ℝ)^(2*b))*Real.sqrt (((N : ℝ)^(2*(b+D+1)))⁻¹)*Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt hmN) (Real.sqrt_le_sqrt hpN)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hQ
    _ = (Real.sqrt A*Q)*((N : ℝ)^(D+1))⁻¹ := by
      rw [Real.sqrt_mul hA,show 2*b=b*2 by omega,pow_mul,Real.sqrt_sq (by positivity),
        show 2*(b+D+1)=(b+D+1)*2 by omega,pow_mul,←inv_pow,Real.sqrt_sq (by positivity)]
      rw [show b+D+1=b+(D+1) by omega,pow_add]
      field_simp
      ring
    _ ≤ (N : ℝ)*((N : ℝ)^(D+1))⁻¹ := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

/-- The good and bad contributions of the localized smooth expansion are
both negligible, while only the good derivative growth exponent determines
how large the truncation order must be. -/
theorem localized_remainder_arbitrarily_small (a b D : ℕ) (A A' B Q : ℝ)
    (C H δ R : ℕ → ℝ) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hgrowth : ∀ N, 0 < N → C N ≤ A*(N : ℝ)^a)
    (hm : ∀ᶠ N in atTop, H N ≤ A'*(N : ℝ)^(2*b))
    (hp : ∀ p : ℕ, ∀ᶠ N in atTop, δ N ≤ ((N : ℝ)^p)⁻¹)
    (hrem : ∀ᶠ N in atTop, R N ≤
      C N*(Real.sqrt N)⁻¹^(2*(a+D+1)+2)*B + Real.sqrt (H N)*Real.sqrt (δ N)*Q) :
    ∀ᶠ N in atTop, R N ≤ ((N : ℝ)^D)⁻¹ := by
  have hmain := arbitrarily_small_entry_remainder a (D+1) A B C
    (fun N => C N*(Real.sqrt N)⁻¹^(2*(a+(D+1))+2)*B) hA hB hgrowth (fun _ _ => le_rfl)
  have htail := sqrt_moment_probability_arbitrarily_small b (D+1) A' Q H δ hA' hQ hm hp
  filter_upwards [hmain,htail,hrem,eventually_ge_atTop 2] with N hmainN htailN hremN hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNtwo : (2 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    R N ≤ ((N : ℝ)^(D+1))⁻¹ + ((N : ℝ)^(D+1))⁻¹ :=
      hremN.trans (add_le_add (by simpa only [Nat.add_assoc] using hmainN) htailN)
    _ = 2*((N : ℝ)^(D+1))⁻¹ := by ring
    _ ≤ (N : ℝ)*((N : ℝ)^(D+1))⁻¹ := mul_le_mul_of_nonneg_right hNtwo (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

end PolynomialWigner
