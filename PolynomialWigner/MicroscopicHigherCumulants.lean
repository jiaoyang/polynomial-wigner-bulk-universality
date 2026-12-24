import PolynomialWigner.MicroscopicProductBudget
import PolynomialWigner.CumulantChannelMoments

/-! Actual higher cumulants in the scalar product expansion have the
N⁻¹/² scale: N² entry coordinates, N⁻³/² third cumulants, and the N⁻¹
normalized entry trace. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1000000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

def singleHigherCumulantTuple {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d))
    (L : ℕ) (z : EntryIndex k N → ℂ) : ℂ :=
  ∑ v : EntryIndex k N × Bool,∑ q∈cumulantNonlinearOrders L,
    W.entryCumulantCoefficient N v.1 v.2 q*singleEntryProductDerivative P p hP ζ hζ l v q z

def singleHigherCumulantBudget {ι : Type*} (d : ℕ) (l : List ι) (L : ℕ) (M K B : ℝ) : ℝ :=
  (2*k:ℝ)*∑ q∈cumulantNonlinearOrders L,
    W.entryCumulantBudget q*singleProductDerivativeBudget d l q M K B

theorem singleHigherCumulantBudget_nonneg {ι : Type*} (d : ℕ) (l : List ι) (L : ℕ) (M K B : ℝ)
    (hM : 0≤M) (hK : 0≤K) (hB : 0≤B) : 0≤W.singleHigherCumulantBudget d l L M K B := by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun q _=>mul_nonneg (W.entryCumulantBudget_nonneg q)
    (singleProductDerivativeBudget_nonneg d l q M K B hM hK hB))

/-- The true finite sum over all independent entry blocks. No derivative or
aggregate cumulant estimate is an input. -/
theorem singleHigherCumulantTuple_bound {d N : ℕ} {ι : Type*}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℂ) (hζ : ζ.im≠0) (S : ι → SingleResolventTraceData d) (l : List ι)
    (L : ℕ) (z : EntryIndex k N → ℂ) (M K B : ℝ)
    (hM : 0≤M) (hK : 0≤K) (hBnonneg : 0≤B) (hN : 0<N)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ i,‖(S i).scale‖*(∑ a,∑ b,‖(S i).B a b‖)≤B)
    (hshift : ∀ i,‖(S i).shift‖≤B)
    (hζG : ∀ i j,‖((P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹) i j‖≤M)
    (hG : ∀ s i j,‖((P.evaluate (S s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤M) :
    ‖W.singleHigherCumulantTuple P p hP ζ hζ (l.map S) L z‖≤
      W.singleHigherCumulantBudget d l L M K B*(Real.sqrt N)⁻¹ := by
  have hNs : 0<Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hsq : (Real.sqrt N)^2=(N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hscale := inverse_sqrt_entry_scale N hN
  let A := ∑ q∈cumulantNonlinearOrders L,
    W.entryCumulantBudget q*singleProductDerivativeBudget d l q M K B
  have hA : 0≤A := Finset.sum_nonneg (fun q _=>mul_nonneg (W.entryCumulantBudget_nonneg q)
    (singleProductDerivativeBudget_nonneg d l q M K B hM hK hBnonneg))
  have hD (v : EntryIndex k N × Bool) (q : ℕ×ℕ) :
      ‖singleEntryProductDerivative P p hP ζ hζ (l.map S) v q z‖≤
        (N:ℝ)⁻¹*singleProductDerivativeBudget d l q M K B := by
    have hr : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1=>z j)=z :=
      replaceEntry_original (fun j z=>z j) v.1 z
    apply microscopic_singleEntryProductJet_bound P p hP ζ hζ S l v (fun j=>z j)
      M K B hM hK hN hKentries hB hshift q (z v.1).re (z v.1).im
    · simpa only [Complex.eta,hr] using hζG
    · simpa only [Complex.eta,hr] using hG
  have hv (v : EntryIndex k N × Bool) :
      ‖∑ q∈cumulantNonlinearOrders L,W.entryCumulantCoefficient N v.1 v.2 q*
        singleEntryProductDerivative P p hP ζ hζ (l.map S) v q z‖≤
          (Real.sqrt N)⁻¹^3*(N:ℝ)⁻¹*A := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ q∈cumulantNonlinearOrders L,
          (Real.sqrt N)⁻¹^3*(N:ℝ)⁻¹*
            (W.entryCumulantBudget q*singleProductDerivativeBudget d l q M K B) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq2 : 2≤q.1+q.2 := (Finset.mem_filter.mp hq).2
        have hκ := (W.entryCumulantCoefficient_bound N hN v.1 v.2 q).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hscale.1 hscale.2 (by omega : 3≤q.1+q.2+1))
            (W.entryCumulantBudget_nonneg q))
        rw [norm_mul]
        exact (mul_le_mul hκ (hD v q) (norm_nonneg _)
          (mul_nonneg (by positivity) (W.entryCumulantBudget_nonneg q))).trans_eq (by ring)
      _ = _ := by rw [←Finset.mul_sum]
  apply (norm_sum_entry_remainders_le _ _ (mul_nonneg (by positivity) hA) hv).trans_eq
  dsimp only [singleHigherCumulantBudget,A]
  push_cast
  have he : (N:ℝ)^2*(Real.sqrt N)⁻¹^3*(N:ℝ)⁻¹=(Real.sqrt N)⁻¹ := by
    field_simp
    linear_combination -(N:ℝ)*Real.sqrt N*hsq
  calc
    _ = (2*k:ℝ)*((N:ℝ)^2*(Real.sqrt N)⁻¹^3*(N:ℝ)⁻¹)*
      (∑ q∈cumulantNonlinearOrders L,W.entryCumulantBudget q*singleProductDerivativeBudget d l q M K B) := by ring
    _ = _ := by rw [he]; ring

end WignerInput
end PolynomialWigner
