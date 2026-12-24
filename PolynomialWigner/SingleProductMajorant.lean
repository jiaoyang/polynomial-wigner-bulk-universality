import PolynomialWigner.MicroscopicProductBudget
import PolynomialWigner.ActualReplacementEvent

/-! Canonical Taylor-box control for actual single-resolvent products,
derived from the original one-resolvent event and small-entry replacement. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1000000

/-- A fixed finite derivative budget for the whole Taylor rectangle. -/
def singleProductTaylorBudget {ι : Type*} (d : ℕ) (l : List ι) (L : ℕ) (M K B : ℝ) : ℝ :=
  ∑ q∈cumulantRectangle (L+1,L+1),singleProductDerivativeBudget d l q M K B

theorem singleProductTaylorBudget_nonneg {ι : Type*} (d : ℕ) (l : List ι) (L : ℕ)
    (M K B : ℝ) (hM : 0≤M) (hK : 0≤K) (hB : 0≤B) :
    0≤singleProductTaylorBudget d l L M K B :=
  Finset.sum_nonneg (fun q _=>singleProductDerivativeBudget_nonneg d l q M K B hM hK hB)

theorem singleEntryProductMajorant_bound {k d N : ℕ} {ι : Type*}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℂ) (hζ : ζ.im≠0) (S : ι → SingleResolventTraceData d) (l : List ι)
    (L : ℕ) (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) (M K B : ℝ)
    (hM : 0≤M) (hK : 0≤K) (hN : 0<N)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ i,‖(S i).scale‖*(∑ a,∑ b,‖(S i).B a b‖)≤B)
    (hshift : ∀ i,‖(S i).shift‖≤B)
    (hζG : ∀ t∈entryUnitSquare,∀ i j,‖((P.evaluate ζ
      (hermitianMatricesFromEntries (contractEntry v.1 z t)))⁻¹) i j‖≤M)
    (hG : ∀ t∈entryUnitSquare,∀ s i j,‖((P.evaluate (S s).z
      (hermitianMatricesFromEntries (contractEntry v.1 z t)))⁻¹) i j‖≤M) :
    entryJetMajorant (singleEntryProductDerivative P p hP ζ hζ (l.map S) v) v.1 L z≤
      (N:ℝ)⁻¹*singleProductTaylorBudget d l L M K B := by
  apply (entryJetMajorant_le _ v.1 L z
    (fun q=>(N:ℝ)⁻¹*singleProductDerivativeBudget d l q M K B) ?_).trans_eq
  · exact (Finset.mul_sum _ _ _).symm
  · intro q _ t ht
    let z' := contractEntry v.1 z t
    have hr : replaceEntry v.1 (z' v.1) (fun j : OtherEntry v.1=>z' j)=z' :=
      replaceEntry_original (fun j z=>z j) v.1 z'
    apply microscopic_singleEntryProductJet_bound P p hP ζ hζ S l v (fun j=>z' j)
      M K B hM hK hN hKentries hB hshift q (z' v.1).re (z' v.1).im
    · simpa only [Complex.eta,hr] using hζG t ht
    · simpa only [Complex.eta,hr] using hG t ht

/-- The Taylor square is controlled by original resolvent entries. No
resolvent estimate at an independently conditioned tuple is assumed. -/
theorem singleEntryProductMajorant_bound_of_original {k d N : ℕ} {ι : Type*}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℂ) (hζ : ζ.im≠0) (S : ι → SingleResolventTraceData d) (l : List ι)
    (L : ℕ) (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) (M K B ρ : ℝ)
    (hM : 0≤M) (hK : 0≤K) (hρ : 0≤ρ) (hN : 0<N)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ i,‖(S i).scale‖*(∑ a,∑ b,‖(S i).B a b‖)≤B)
    (hshift : ∀ i,‖(S i).shift‖≤B)
    (hζG : ∀ i j,‖((P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹) i j‖≤M)
    (hG : ∀ s i j,‖((P.evaluate (S s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤M)
    (hz : ‖z v.1‖≤ρ)
    (hsmall : (((2*(d+1):ℕ):ℝ)^2)*M*(8*K*ρ)≤1/2)
    (hcorrection : 2*(((2*(d+1):ℕ):ℝ)^3)*M*(8*K*ρ)≤1) :
    entryJetMajorant (singleEntryProductDerivative P p hP ζ hζ (l.map S) v) v.1 L z≤
      (N:ℝ)⁻¹*singleProductTaylorBudget d l L (2*M) K B := by
  apply singleEntryProductMajorant_bound P p hP ζ hζ S l L v z (2*M) K B
    (by positivity) hK hN hKentries hB hshift
  · exact P.hermitian_replacement_box_from_original p hP ζ hζ v.1 z M K ρ hM hK hρ hN
      hKentries hζG hz hsmall hcorrection
  · intro t ht s
    exact P.hermitian_replacement_box_from_original p hP (S s).z (S s).hz v.1 z M K ρ hM hK hρ hN
      hKentries (hG s) hz hsmall hcorrection t ht

namespace JetMonomial
variable {ι Z : Type*}
theorem cost_polynomialBound (R : Z → ℝ) (hR : ∀ z,1≤R z)
    (C : ι → (ℕ×ℕ) → Z → ℝ) (hC : ∀ i q,NormPolynomialBound R (C i q)) (l : JetMonomial ι) :
    NormPolynomialBound R (fun z=>cost (fun i q=>C i q z) l) := by
  induction l with
  | nil => exact .constant 1
  | cons a l ih => exact (hC a.label a.order).mul ih hR
end JetMonomial
namespace JetPolynomial
variable {ι Z : Type*}
theorem cost_polynomialBound (R : Z → ℝ) (hR : ∀ z,1≤R z)
    (C : ι → (ℕ×ℕ) → Z → ℝ) (hC : ∀ i q,NormPolynomialBound R (C i q)) (P : JetPolynomial ι) :
    NormPolynomialBound R (fun z=>cost (fun i q=>C i q z) P) := by
  induction P with
  | nil => exact .constant 0
  | cons t P ih =>
    exact ((NormPolynomialBound.constant ‖t.1‖).mul
      (JetMonomial.cost_polynomialBound R hR C hC t.2) hR).add ih hR
end JetPolynomial

namespace SupportedResolventWord
/-- The numerical word budget is a genuine fixed polynomial bound. -/
theorem boundConstant_polynomialBound (D : ℝ) (e : SupportedResolventWord) :
    NormPolynomialBound (fun M : ℝ=>max 1 |M|) (fun M=>boundConstant M D e) := by
  have hR (M : ℝ) : 1≤max 1 |M| := le_max_left _ _
  induction e with
  | zero => exact .constant 0
  | single b => exact ⟨1,zero_le_one,1,fun M=>by simpa only [one_mul,pow_one,Real.norm_eq_abs] using le_max_right 1 |M|⟩
  | regular => exact .constant 1
  | add e f he hf => exact he.add hf hR
  | join b e f he hf => exact ((NormPolynomialBound.constant D).mul he hR).mul hf hR
end SupportedResolventWord

theorem singleProductDerivativeBudget_polynomialBound {ι : Type*}
    (d : ℕ) (l : List ι) (q : ℕ×ℕ) (K B : ℝ) :
    NormPolynomialBound (fun M : ℝ=>max 1 |M|) (fun M=>singleProductDerivativeBudget d l q M K B) := by
  apply JetPolynomial.cost_polynomialBound _ (fun _=>le_max_left _ _)
  intro i r
  have hw := SupportedResolventWord.boundConstant_polynomialBound
    (((2*(d+1):ℕ):ℝ)^2*(2*K)) (SupportedResolventWord.mixedSingle r)
  cases i with
  | none => exact (NormPolynomialBound.constant _).mul hw (fun _=>le_max_left _ _)
  | some i =>
    exact ((NormPolynomialBound.constant B).mul hw (fun _=>le_max_left _ _)).add
      (.constant B) (fun _=>le_max_left _ _)

theorem singleProductTaylorBudget_polynomialBound {ι : Type*}
    (d : ℕ) (l : List ι) (L : ℕ) (K B : ℝ) :
    NormPolynomialBound (fun M : ℝ=>max 1 |M|) (fun M=>singleProductTaylorBudget d l L M K B) := by
  exact normPolynomialBound_finset_sum _ (fun _=>le_max_left _ _) _ _
    (fun q _=>singleProductDerivativeBudget_polynomialBound d l q K B)

theorem singleProductTaylorBudget_exists_power {ι : Type*}
    (d : ℕ) (l : List ι) (L : ℕ) (K B : ℝ) :
    ∃ A : ℝ,0≤A ∧∃ s : ℕ,∀ M : ℝ,1≤M →singleProductTaylorBudget d l L M K B≤A*M^s := by
  obtain ⟨A,hA,s,hs⟩ := singleProductTaylorBudget_polynomialBound d l L K B
  refine ⟨A,hA,s,fun M hM=>?_⟩
  have hm : max 1 |M|=M := by rw [abs_of_nonneg (zero_le_one.trans hM),max_eq_right hM]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,hm] using hs M)

end PolynomialWigner
