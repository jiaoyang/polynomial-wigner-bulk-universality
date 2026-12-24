import PolynomialWigner.SingleProductMajorant
import PolynomialWigner.MicroscopicHigherCumulants
import PolynomialWigner.SingleProductCalculus

/-! Uniform rough moments and stochastic bounds for the actual scalar
higher-cumulant observable, also for moving spectral parameters. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1200000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem continuous_singleHigherCumulantTuple {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d)) (L : ℕ) :
    Continuous (W.singleHigherCumulantTuple (N:=N) P p hP ζ hζ l L) := by
  apply continuous_finset_sum
  intro v _
  apply continuous_finset_sum
  intro q _
  exact continuous_const.mul (continuous_singleEntryProductDerivative P p hP ζ hζ l v q)

theorem singleHigherCumulantBudget_polynomialBound {ι : Type*} (d : ℕ) (l : List ι) (L : ℕ) (K B : ℝ) :
    NormPolynomialBound (fun M : ℝ=>max 1 |M|) (fun M=>W.singleHigherCumulantBudget d l L M K B) := by
  apply (NormPolynomialBound.constant (2*k:ℝ)).mul _ (fun _=>le_max_left _ _)
  apply normPolynomialBound_finset_sum _ (fun _=>le_max_left _ _) _ _
  intro q _
  exact (NormPolynomialBound.constant (W.entryCumulantBudget q)).mul
    (singleProductDerivativeBudget_polynomialBound d l q K B) (fun _=>le_max_left _ _)

theorem singleHigherCumulantBudget_stochasticallyDominated {ι : Type*}
    {M : ℕ → Ω → ℝ} (hM : StochasticallyDominated μ M (fun _=>1))
    (d : ℕ) (l : List ι) (L : ℕ) (K B : ℝ) :
    StochasticallyDominated μ (fun N ω=>W.singleHigherCumulantBudget d l L (M N ω) K B) (fun _=>1) := by
  classical
  have hs (s : Finset (ℕ×ℕ)) : StochasticallyDominated μ
      (fun N ω=>∑ q∈s,W.entryCumulantBudget q*singleProductDerivativeBudget d l q (M N ω) K B) (fun _=>1) := by
    induction s using Finset.induction_on with
    | empty => simpa using stochasticallyDominated_const (μ:=μ) 0
    | @insert q s hq ih =>
      simpa only [Finset.sum_insert hq] using
        ((singleProductDerivativeBudget_stochasticallyDominated hM d l q K B).const_mul
          (W.entryCumulantBudget q)).add_one_scale ih
  exact (hs (cumulantNonlinearOrders L)).const_mul (2*k)

/-- Constants and the envelope exponent are chosen before matrix size and
before the moving deterministic spectral parameters. -/
theorem singleHigherCumulantTuple_uniform_growth {d : ℕ} {ι : Type*}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℕ → ℂ) (hζ : ∀ N,(ζ N).im≠0) (S : ℕ → ι → SingleResolventTraceData d) (l : List ι)
    (L : ℕ) (C K B : ℝ) (r : ℕ) (_hC : 0≤C) (hK : 0≤K) (hBnonneg : 0≤B)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ N i,‖(S N i).scale‖*(∑ a,∑ b,‖(S N i).B a b‖)≤B)
    (hshift : ∀ N i,‖(S N i).shift‖≤B)
    (hζG : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) i j,
      ‖((P.evaluate (ζ N) (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (hG : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) s i j,
      ‖((P.evaluate (S N s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r) :
    ∃ A : ℝ,0≤A ∧∃ s : ℕ,∀ N,0<N →∀ z : EntryIndex k N → ℂ,
      ‖W.singleHigherCumulantTuple P p hP (ζ N) (hζ N) (l.map (S N)) L z‖≤
        A*((N:ℝ)*entryNormEnvelope z)^s := by
  obtain ⟨A,hA,s,hs⟩ := W.singleHigherCumulantBudget_polynomialBound d l L K B
  refine ⟨A*(max 1 C)^s,by positivity,r*s,?_⟩
  intro N hN z
  let R := (N:ℝ)*entryNormEnvelope z
  have hR : 1≤R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (entryNormEnvelope_one_le z)
  let M := max 1 C*R^r
  have hM : 1≤M := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hR)
  have hg : C*R^r≤M := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hb := W.singleHigherCumulantTuple_bound P p hP (ζ N) (hζ N) (S N) l L z M K B
    (zero_le_one.trans hM) hK hBnonneg hN hKentries (hB N) (hshift N)
    (fun i j=>(hζG N hN z i j).trans hg) (fun a i j=>(hG N hN z a i j).trans hg)
  have hbudget := W.singleHigherCumulantBudget_nonneg d l L M K B (zero_le_one.trans hM) hK hBnonneg
  have hpow : W.singleHigherCumulantBudget d l L M K B≤A*M^s := by
    have hm : max 1 |M|=M := by rw [abs_of_nonneg (zero_le_one.trans hM),max_eq_right hM]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,hm] using hs M)
  exact (hb.trans (mul_le_of_le_one_right hbudget (inverse_sqrt_entry_scale N hN).2)).trans
    (hpow.trans_eq (by dsimp [M,R]; rw [mul_pow,pow_mul]; ring))

/-- The actual higher-cumulant sum has stochastic size N⁻¹/² from the
ordinary one-resolvent entry bound, with its full coordinate count included. -/
theorem singleHigherCumulantTuple_stochasticallyDominated {d : ℕ} {ι : Type*}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℕ → ℂ) (hζ : ∀ N,(ζ N).im≠0) (S : ℕ → ι → SingleResolventTraceData d) (l : List ι)
    (L : ℕ) (K B : ℝ) (hK : 0≤K) (hBnonneg : 0≤B)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ N i,‖(S N i).scale‖*(∑ a,∑ b,‖(S N i).B a b‖)≤B)
    (hshift : ∀ N i,‖(S N i).shift‖≤B)
    (M : ℕ → Ω → ℝ) (hM : ∀ N ω,0≤M N ω)
    (hMsd : StochasticallyDominated μ M (fun _=>1))
    (hζG : ∀ N,0<N →∀ ω i j,‖((P.evaluate (ζ N) (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω)
    (hG : ∀ N,0<N →∀ ω s i j,‖((P.evaluate (S N s).z (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω) :
    StochasticallyDominated μ
      (fun N ω=>‖W.singleHigherCumulantTuple P p hP (ζ N) (hζ N) (l.map (S N)) L (W.entryTuple N ω)‖)
      (fun N=>(N:ℝ)^(-(1/2:ℝ))) := by
  have hscale : StochasticallyDominated μ (fun N (_ : Ω)=>(N:ℝ)^(-(1/2:ℝ)))
      (fun N=>(N:ℝ)^(-(1/2:ℝ))) := by
    apply stochasticallyDominated_of_bound
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    · exact Eventually.of_forall (fun N _=>by rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
  have hb := (W.singleHigherCumulantBudget_stochasticallyDominated hMsd d l L K B).mul hscale
  simp only [one_mul] at hb
  apply hb.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1] with N hN ω
  have hNpos : 0<N := by omega
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (mul_nonneg
    (W.singleHigherCumulantBudget_nonneg d l L _ K B (hM N ω) hK hBnonneg)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)),Real.rpow_neg (Nat.cast_nonneg N),←Real.sqrt_eq_rpow]
  exact W.singleHigherCumulantTuple_bound P p hP (ζ N) (hζ N) (S N) l L (W.entryTuple N ω)
    (M N ω) K B (hM N ω) hK hBnonneg hNpos hKentries (hB N) (hshift N)
    (by simpa only [W.hermitianMatricesFromEntries_entryTuple] using hζG N hNpos ω)
    (by simpa only [W.hermitianMatricesFromEntries_entryTuple] using hG N hNpos ω)

end WignerInput
end PolynomialWigner
