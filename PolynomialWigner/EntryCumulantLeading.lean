import PolynomialWigner.EntryCumulantCovariance

/-! Exact extraction of the second-cumulant terms from a total-order sum. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- Multiplicity orders corresponding to cumulants of order at least three. -/
def cumulantNonlinearOrders (L : ℕ) : Finset (ℕ × ℕ) :=
  (cumulantTotalOrders L).filter (fun q => 2 ≤ q.1+q.2)

/-- A total-order sum consists of its mean, the two coordinate covariances,
and the genuine higher-cumulant terms. -/
theorem cumulantTotalOrders_extract_leading (L : ℕ) (hL : 1 ≤ L)
    {A : Type*} [AddCommMonoid A] (f : (ℕ × ℕ) → A) :
    (∑ q ∈ cumulantTotalOrders L, f q) =
      f (0,0) + f (1,0) + f (0,1) + ∑ q ∈ cumulantNonlinearOrders L, f q := by
  have hlo : (cumulantTotalOrders L).filter (fun q => ¬ 2 ≤ q.1+q.2) =
      {(0,0),(1,0),(0,1)} := by
    ext q
    rcases q with ⟨i,j⟩
    simp only [Finset.mem_filter,cumulantTotalOrders,mem_cumulantRectangle,
      Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (cumulantTotalOrders L)
    (fun q : ℕ × ℕ => 2 ≤ q.1+q.2) f
  rw [hlo] at hsplit
  have hsmall : (∑ q ∈ ({(0,0),(1,0),(0,1)} : Finset (ℕ × ℕ)), f q) =
      f (0,0)+f (1,0)+f (0,1) := by
    rw [Finset.sum_insert (by decide : (0,0) ∉ ({(1,0),(0,1)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by decide : (1,0) ∉ ({(0,1)} : Finset (ℕ × ℕ))),Finset.sum_singleton]
    exact (add_assoc _ _ _).symm
  rw [hsmall] at hsplit
  simpa only [cumulantNonlinearOrders,add_comm] using hsplit.symm

/-- For actual Wigner cumulants the mean term vanishes exactly. -/
theorem WignerInput.entryCumulant_extract_leading
    {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : WignerInput k β Ω μ) (N : ℕ) (a : EntryIndex k N) (c₀ : Bool)
    (L : ℕ) (hL : 1 ≤ L) (V : (ℕ × ℕ) → ℂ) :
    (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q * V q) =
      W.entryCumulantCoefficient N a c₀ (1,0) * V (1,0) +
      W.entryCumulantCoefficient N a c₀ (0,1) * V (0,1) +
      ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantCoefficient N a c₀ q * V q := by
  rw [cumulantTotalOrders_extract_leading L hL]
  have hz : W.entryCumulantCoefficient N a c₀ 0 = 0 := W.entryCumulantCoefficient_zero N a c₀
  simp only [W.entryCumulantCoefficient_zero,hz,zero_mul,zero_add]

end PolynomialWigner
