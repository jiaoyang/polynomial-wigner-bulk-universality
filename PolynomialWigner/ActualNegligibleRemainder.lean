import PolynomialWigner.ConcreteMomentRemainder
import PolynomialWigner.UniformMomentMajorant
import PolynomialWigner.SummedLocalizedRemainder

/-! An arbitrary-power Taylor remainder in the actual high-moment identity. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Fixed-size norm integrability follows from a uniform scalar-entry bound.
The rough exponent is preserved; only the harmless fixed-size constant changes. -/
theorem normPolynomialBound_of_entry_bound {k N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : (EntryIndex k N → ℂ) → Matrix n n ℂ) (C : ℝ) (r : ℕ) (hC : 0 ≤ C)
    (hA : ∀ z i j, ‖A z i j‖ ≤ C*((N : ℝ)*entryNormEnvelope z)^r) :
    NormPolynomialBound entryNormEnvelope A := by
  refine ⟨(Fintype.card n : ℝ)*C*(N : ℝ)^r,by positivity,r,fun z => ?_⟩
  have hR := zero_le_one.trans (entryNormEnvelope_one_le z)
  apply matrix_opNorm_le_row_sum _ _ (by positivity)
  intro i
  calc
    (∑ j, ‖A z i j‖) ≤ ∑ _j : n, C*((N : ℝ)*entryNormEnvelope z)^r :=
      Finset.sum_le_sum (fun j _ => hA z i j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow]; ring

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual difference left after matching covariance contraction and
retaining every higher cumulant through the chosen truncation order. -/
def actualMomentCumulantResidual {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m L : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ) : ℂ :=
  let X := fun ω r => W.X N r ω
  let Gs := fun ω => P.physicalResolvent T.zs (X ω)
  let Gt := fun ω => P.physicalResolvent T.zt (X ω)
  let Y := fun ω => P.physicalTwoResolvent T.zs T.zt (X ω) T.Ba
  let F := fun ω => actualHighMomentTest P T l m (X ω)
  let U := fun v : EntryIndex k N × Bool => physicalEntryDirection P.K v.1 v.2
  (∫ ω, φ (P.physicalRandomPart (X ω) * Y ω -
      ∑ v, W.entryCoordinateVariance N v • (U v * (Gs ω * U v * Y ω + Y ω * U v * Gt ω))) * F ω ∂μ) -
    (∑ v, W.entryCoordinateVariance N v *
      ∫ ω, φ (U v * Y ω) * actualHighMomentDerivative P p hP T l m v (W.entryTuple N ω) ∂μ) -
    (∑ v, ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantCoefficient N v.1 v.2 q *
      ∫ ω, actualEntryMomentDerivative P p hP T l m φ v q (W.entryTuple N ω) ∂μ)

/-- The actual all-entry cumulant Taylor remainder is smaller than every
prescribed inverse power of N. Smoothness, majorants, weighted moments,
conditioning, and the O(N²) coordinate count are all proved internally.
The analytic inputs are uniform rough one-resolvent bounds and an overwhelming
good event with bounded replacement-box resolvents. -/
theorem actual_moment_cumulant_remainder_negligible [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d)) (m D : ℕ)
    (φ : ∀ N, Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (C M K CB P₀ : ℝ) (r : ℕ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional (φ N) (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ S ∈ T::l, ∀ N, 0 < N → ∀ (z : EntryIndex k N → ℂ) (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r)
    (G : ∀ N, (EntryIndex k N × Bool) → Set Ω) (δ : ℕ → ℝ)
    (hδ : ∀ N, 0 ≤ δ N) (hGm : ∀ N v, MeasurableSet (G N v))
    (hgood : ∀ N, 0 < N → ∀ v ω, ω ∈ G N v → ∀ t ∈ entryUnitSquare,
      ∀ S ∈ T::l, ∀ (b : Bool) i j,
        ‖((P.evaluate (if b then S.zt else S.zs)
          (hermitianMatricesFromEntries (contractEntry v.1 (W.entryTuple N ω) t)))⁻¹) i j‖ ≤ M)
    (hbad : ∀ N v, μ (G N v)ᶜ ≤ ENNReal.ofReal (δ N))
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, δ N ≤ ((N : ℝ)^q)⁻¹) :
    let L := 2*((2*m+2)+D+3)
    ∀ᶠ N in atTop,
      ‖W.actualMomentCumulantResidual P p hP T l m L (φ N)‖ ≤ ((N : ℝ)^D)⁻¹ := by
  let L := 2*((2*m+2)+D+3)
  let Cmaj := fun N (v : EntryIndex k N × Bool) =>
    entryJetMajorant (actualEntryMomentDerivative P p hP T l m (φ N) v) v.1 L
  let A := actualMomentRoughConstant (d := d) K CB P₀ l.length m L *
    (max 1 C)^actualMomentRoughDegree l.length m L
  let s := r*actualMomentRoughDegree l.length m L+2*m+2
  let Bgood := actualMomentMajorantConstant (d := d) M K CB P₀ l.length m L
  let Hconst := A^2 * (((k : ℝ)+1)^(2*(s+(2*L+2))) *
    (1+(k : ℝ)*W.entryMomentConstant (2*(s+(2*L+2)))))
  let b := 3*s+2*(2*L+2)+1
  have hA : 0 ≤ A := mul_nonneg (actualMomentRoughConstant_nonneg K CB P₀ _ _ _ hK hCB hP₀)
    (pow_nonneg (by positivity) _)
  have hBgood : 0 ≤ Bgood := actualMomentMajorantConstant_nonneg M K CB P₀ _ _ _ hM hK hP₀
  have hHconst : 0 ≤ Hconst := by
    have hh := W.entryMomentConstant_nonneg (2*(s+(2*L+2)))
    dsimp [Hconst]
    positivity
  have hCm : ∀ N v, Measurable (Cmaj N v) := fun N v =>
    (continuous_entryJetMajorant _ (fun q => continuous_actualEntryMomentDerivative P p hP T l m (φ N) v q)
      v.1 L).measurable
  have hCmaj : ∀ N v z, 0 ≤ Cmaj N v z := fun N v =>
    entryJetMajorant_nonneg _ (fun q => continuous_actualEntryMomentDerivative P p hP T l m (φ N) v q) v.1 L
  have hbound := actualEntryMomentMajorant_uniform_bound P p hP T l m L φ C K CB P₀ r
    hC hK hCB hP₀ hKentries hB hD hφ hrough
  have hsecond := W.uniform_majorant_second_moments Cmaj hCmaj hCm A s (2*L+2) hA hbound
  apply summed_localized_remainder_arbitrarily_small k (2*m+2) b D Bgood Hconst
    (W.entryRemainderConstant L) (W.entryExceptionalConstant L)
    (fun N => Bgood*(N : ℝ)^(2*m+2)) (fun N => Hconst*(N : ℝ)^(2*b)) δ
    (fun N => ‖W.actualMomentCumulantResidual P p hP T l m L (φ N)‖)
    hBgood hHconst (W.entryRemainderConstant_nonneg L) (W.entryExceptionalConstant_nonneg L)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ _ => le_rfl)
    (Eventually.of_forall (fun _ => le_rfl)) htail
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : 0 < N := by omega
  have hroughN : ∀ S ∈ T::l, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) := by
    intro S hS b
    exact normPolynomialBound_of_entry_bound _ C r hC (fun z i j => hrough S hS N hNpos z b i j)
  obtain ⟨R,hR,hrem⟩ := W.actual_localized_high_moment_identity P p hP N hNpos T l m L
    (by dsimp [L]; omega) (φ N) hroughN (Cmaj N) (G N)
    (fun _ => Bgood*(N : ℝ)^(2*m+2)) (fun _ => Hconst*(N : ℝ)^(2*b)) (fun _ => δ N)
    (hCmaj N) (fun _ => by positivity) (fun _ => hδ N) (hCm N) (hGm N)
    (by
      intro v y x q hq u w hu hw
      rw [actualEntryMomentDerivative_frozen P p hP T l m (φ N) v q y (⟨u,w⟩ : ℂ)]
      exact norm_derivative_le_entryJetMajorant _
        (fun q => continuous_actualEntryMomentDerivative P p hP T l m (φ N) v q)
        v.1 L q hq x y u w hu hw)
    (fun v q hq => (hsecond N hNpos v q hq).1)
    (fun v q hq => (hsecond N hNpos v q hq).2)
    (fun v ω hω => actualEntryMomentMajorant_bound P p hP T l m L (φ N) v (W.entryTuple N ω)
      M K CB P₀ hM hK hP₀ hNpos hKentries hB hD (hφ N hNpos v) (hgood N hNpos v ω hω))
    (hbad N)
  have he : W.actualMomentCumulantResidual P p hP T l m L (φ N) = R := by
    unfold actualMomentCumulantResidual
    dsimp only at hR ⊢
    rw [hR]
    ring
  rw [he]
  apply hrem.trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast card_entryCoordinates_le k N)
  have hRC := W.entryRemainderConstant_nonneg L
  have hEC := W.entryExceptionalConstant_nonneg L
  positivity

end WignerInput
end PolynomialWigner
