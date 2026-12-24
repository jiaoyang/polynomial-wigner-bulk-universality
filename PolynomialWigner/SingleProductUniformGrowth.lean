import PolynomialWigner.SingleProductMajorant
import PolynomialWigner.UniformMomentMajorant

/-! Uniform rough growth of the actual single-resolvent Taylor majorant. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1000000

/-- The rough exponent and constant precede matrix size, entry label, and
spectral parameters. This discharges the quantitative second-moment input
of the localized scalar loop equation. -/
theorem singleEntryProductMajorant_uniform_growth {k d : ℕ} {ι : Type*}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℕ → ℂ) (hζ : ∀ N,(ζ N).im≠0) (S : ℕ → ι → SingleResolventTraceData d) (l : List ι)
    (L : ℕ) (C K B : ℝ) (r : ℕ) (hK : 0≤K) (hBnonneg : 0≤B)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ N i,‖(S N i).scale‖*(∑ a,∑ b,‖(S N i).B a b‖)≤B)
    (hshift : ∀ N i,‖(S N i).shift‖≤B)
    (hζG : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) i j,
      ‖((P.evaluate (ζ N) (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (hG : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) s i j,
      ‖((P.evaluate (S N s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r) :
    ∃ A : ℝ,0≤A ∧∃ s : ℕ,∀ N,0<N →∀ (v : EntryIndex k N × Bool) z,
      entryJetMajorant (singleEntryProductDerivative P p hP (ζ N) (hζ N) (l.map (S N)) v) v.1 L z≤
        A*((N:ℝ)*entryNormEnvelope z)^s := by
  obtain ⟨A,hA,s,hs⟩ := singleProductTaylorBudget_exists_power d l L K B
  refine ⟨A*(max 1 C)^s,by positivity,r*s,?_⟩
  intro N hN v z
  let R := (N:ℝ)*entryNormEnvelope z
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hR : 1≤R := one_le_mul_of_one_le_of_one_le hN1 (entryNormEnvelope_one_le z)
  let M := max 1 C*R^r
  have hM : 1≤M := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hR)
  have hg (t : ℝ×ℝ) (ht : t∈entryUnitSquare) :
      C*((N:ℝ)*entryNormEnvelope (contractEntry v.1 z t))^r≤M := by
    have hbase : 0≤(N:ℝ)*entryNormEnvelope (contractEntry v.1 z t) :=
      mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (entryNormEnvelope_one_le _))
    apply mul_le_mul (le_max_right _ _) _ (pow_nonneg hbase _) (zero_le_one.trans (le_max_left _ _))
    apply pow_le_pow_left₀ hbase
    exact mul_le_mul_of_nonneg_left (entryNormEnvelope_contract_le v.1 z t ht) (Nat.cast_nonneg _)
  have hb := singleEntryProductMajorant_bound P p hP (ζ N) (hζ N) (S N) l L v z M K B
    (zero_le_one.trans hM) hK hN hKentries (hB N) (hshift N)
    (fun t ht i j=>(hζG N hN _ i j).trans (hg t ht))
    (fun t ht a i j=>(hG N hN _ a i j).trans (hg t ht))
  have hbudget := singleProductTaylorBudget_nonneg d l L M K B (zero_le_one.trans hM) hK hBnonneg
  have hinv : (N:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hN1
  exact (hb.trans (mul_le_of_le_one_left hbudget hinv)).trans
    ((hs M hM).trans_eq (by dsimp [M,R]; rw [mul_pow,pow_mul]; ring))

end PolynomialWigner
