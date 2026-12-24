import PolynomialWigner.ActualReplacementEvent

/-! Uniform negligible remainders with N-dependent spectral parameters. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
/-- A fixed positive replacement radius satisfies both finite-support
resolvent smallness conditions. -/
theorem exists_replacement_radius (d : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (((2*(d+1) : ℕ) : ℝ)^2)*M*(8*K*ρ) ≤ 1/2 ∧
      2*(((2*(d+1) : ℕ) : ℝ)^3)*M*(8*K*ρ) ≤ 1 := by
  let A := (((2*(d+1) : ℕ) : ℝ)^2)*M*(8*K)
  let B := 2*(((2*(d+1) : ℕ) : ℝ)^3)*M*(8*K)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨ρ,hρ,hsmall⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1/2) (A+B)
  refine ⟨ρ,hρ,?_,?_⟩
  · have hh : A*ρ ≤ 1/2 := by nlinarith [mul_nonneg hB hρ.le]
    simpa only [A,mul_assoc] using hh
  · have hh : B*ρ ≤ 1 := by nlinarith [mul_nonneg hA hρ.le]
    simpa only [B,mul_assoc] using hh

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual all-entry cumulant Taylor remainder is smaller than every
prescribed inverse power of N. Smoothness, majorants, weighted moments,
conditioning, and the O(N²) coordinate count are all proved internally.
The analytic inputs are uniform rough one-resolvent bounds and an overwhelming
good event with bounded replacement-box resolvents. -/
theorem actual_moment_cumulant_remainder_negligible_family [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : ℕ → TwoResolventTraceData d) (l : ℕ → List (TwoResolventTraceData d)) (n m D : ℕ)
    (hlength : ∀ N, (l N).length = n)
    (φ : ∀ N, Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (C M K CB P₀ : ℝ) (r : ℕ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ N, ∀ S ∈ T N::l N, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ N, ∀ S ∈ T N::l N, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional (φ N) (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ N, 0 < N → ∀ S ∈ T N::l N, ∀ (z : EntryIndex k N → ℂ) (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r)
    (G : ∀ N, (EntryIndex k N × Bool) → Set Ω) (δ : ℕ → ℝ)
    (hδ : ∀ N, 0 ≤ δ N) (hGm : ∀ N v, MeasurableSet (G N v))
    (hgood : ∀ N, 0 < N → ∀ v ω, ω ∈ G N v → ∀ t ∈ entryUnitSquare,
      ∀ S ∈ T N::l N, ∀ (b : Bool) i j,
        ‖((P.evaluate (if b then S.zt else S.zs)
          (hermitianMatricesFromEntries (contractEntry v.1 (W.entryTuple N ω) t)))⁻¹) i j‖ ≤ M)
    (hbad : ∀ N v, μ (G N v)ᶜ ≤ ENNReal.ofReal (δ N))
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, δ N ≤ ((N : ℝ)^q)⁻¹) :
    let L := 2*((2*m+2)+D+3)
    ∀ᶠ N in atTop,
      ‖W.actualMomentCumulantResidual P p hP (T N) (l N) m L (φ N)‖ ≤ ((N : ℝ)^D)⁻¹ := by
  let L := 2*((2*m+2)+D+3)
  let Cmaj := fun N (v : EntryIndex k N × Bool) =>
    entryJetMajorant (actualEntryMomentDerivative P p hP (T N) (l N) m (φ N) v) v.1 L
  let A := actualMomentRoughConstant (d := d) K CB P₀ n m L *
    (max 1 C)^actualMomentRoughDegree n m L
  let s := r*actualMomentRoughDegree n m L+2*m+2
  let Bgood := actualMomentMajorantConstant (d := d) M K CB P₀ n m L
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
    (continuous_entryJetMajorant _ (fun q => continuous_actualEntryMomentDerivative P p hP (T N) (l N) m (φ N) v q)
      v.1 L).measurable
  have hCmaj : ∀ N v z, 0 ≤ Cmaj N v z := fun N v =>
    entryJetMajorant_nonneg _ (fun q => continuous_actualEntryMomentDerivative P p hP (T N) (l N) m (φ N) v q) v.1 L
  have hbound : ∀ N, 0 < N → ∀ v z, Cmaj N v z ≤ A*((N : ℝ)*entryNormEnvelope z)^s := by
    intro N hN v z
    simpa only [hlength,Cmaj,A,s] using actualEntryMomentMajorant_uniform_bound_at P p hP
      (T N) (l N) m L (φ N) C K CB P₀ r hC hK hCB hP₀ hN hKentries
      (hB N) (hD N) (hφ N hN) (hrough N hN) v z
  have hsecond := W.uniform_majorant_second_moments Cmaj hCmaj hCm A s (2*L+2) hA hbound
  apply summed_localized_remainder_arbitrarily_small k (2*m+2) b D Bgood Hconst
    (W.entryRemainderConstant L) (W.entryExceptionalConstant L)
    (fun N => Bgood*(N : ℝ)^(2*m+2)) (fun N => Hconst*(N : ℝ)^(2*b)) δ
    (fun N => ‖W.actualMomentCumulantResidual P p hP (T N) (l N) m L (φ N)‖)
    hBgood hHconst (W.entryRemainderConstant_nonneg L) (W.entryExceptionalConstant_nonneg L)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ _ => le_rfl)
    (Eventually.of_forall (fun _ => le_rfl)) htail
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : 0 < N := by omega
  have hroughN : ∀ S ∈ T N::l N, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) := by
    intro S hS b
    exact normPolynomialBound_of_entry_bound _ C r hC (fun z i j => hrough N hNpos S hS z b i j)
  obtain ⟨R,hR,hrem⟩ := W.actual_localized_high_moment_identity P p hP N hNpos (T N) (l N) m L
    (by dsimp [L]; omega) (φ N) hroughN (Cmaj N) (G N)
    (fun _ => Bgood*(N : ℝ)^(2*m+2)) (fun _ => Hconst*(N : ℝ)^(2*b)) (fun _ => δ N)
    (hCmaj N) (fun _ => by positivity) (fun _ => hδ N) (hCm N) (hGm N)
    (by
      intro v y x q hq u w hu hw
      rw [actualEntryMomentDerivative_frozen P p hP (T N) (l N) m (φ N) v q y (⟨u,w⟩ : ℂ)]
      exact norm_derivative_le_entryJetMajorant _
        (fun q => continuous_actualEntryMomentDerivative P p hP (T N) (l N) m (φ N) v q)
        v.1 L q hq x y u w hu hw)
    (fun v q hq => (hsecond N hNpos v q hq).1)
    (fun v q hq => (hsecond N hNpos v q hq).2)
    (by
      intro v ω hω
      simpa only [hlength,Bgood] using actualEntryMomentMajorant_bound P p hP (T N) (l N)
        m L (φ N) v (W.entryTuple N ω) M K CB P₀ hM hK hP₀ hNpos hKentries
        (hB N) (hD N) (hφ N hNpos v) (hgood N hNpos v ω hω))
    (hbad N)
  have he : W.actualMomentCumulantResidual P p hP (T N) (l N) m L (φ N) = R := by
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


/-- The full actual cumulant remainder is negligible using only original
one-resolvent events. Entry replacement events and their probability losses
are derived from Wigner moments and the fixed-support resolvent identity. -/
theorem actual_moment_remainder_negligible_family_of_original [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : ℕ → TwoResolventTraceData d) (l : ℕ → List (TwoResolventTraceData d)) (n m D : ℕ)
    (hlength : ∀ N, (l N).length = n)
    (φ : ∀ N, Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (C M K CB P₀ : ℝ) (r : ℕ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ N, ∀ S ∈ T N::l N, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ N, ∀ S ∈ T N::l N, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional (φ N) (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ N, 0 < N → ∀ S ∈ T N::l N, ∀ (z : EntryIndex k N → ℂ) (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r)
    (O : ℕ → Set Ω) (hOm : ∀ N, MeasurableSet (O N))
    (hgood : ∀ N, 0 < N → ∀ ω, ω ∈ O N → ∀ S ∈ T N::l N, ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (fun r => W.X N r ω))⁻¹) i j‖ ≤ M)
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, μ.real (O N)ᶜ ≤ ((N : ℝ)^q)⁻¹) :
    let L := 2*((2*m+2)+D+3)
    ∀ᶠ N in atTop,
      ‖W.actualMomentCumulantResidual P p hP (T N) (l N) m L (φ N)‖ ≤ ((N : ℝ)^D)⁻¹ := by
  obtain ⟨ρ,hρ,hsmall,hcorrection⟩ := exists_replacement_radius d M K hM hK
  apply W.actual_moment_cumulant_remainder_negligible_family P p hP T l n m D hlength φ C (2*M) K CB P₀ r
    hC (by positivity) hK hCB hP₀ hKentries hB hD hφ hrough
    (fun N _ => O N ∩ W.entryDiskEvent N ρ)
    (fun N => μ.real (O N ∩ W.entryDiskEvent N ρ)ᶜ)
    (fun _ => ENNReal.toReal_nonneg)
    (fun N _ => (hOm N).inter (W.measurableSet_entryDiskEvent N ρ))
  · intro N hN v ω hω t ht S hS b i j
    have hz : (if b then S.zt else S.zs).im ≠ 0 := by cases b <;> simp [S.hs,S.ht]
    apply P.hermitian_replacement_box_from_original p hP _ hz v.1 (W.entryTuple N ω)
      M K ρ hM hK hρ.le hN hKentries _ (hω.2 v.1) hsmall hcorrection t ht i j
    intro i j
    simpa only [W.hermitianMatricesFromEntries_entryTuple] using hgood N hN ω hω.1 S hS b i j
  · intro N v
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact le_rfl
  · exact W.intersect_entryDiskEvent_overwhelming O ρ hρ htail

end WignerInput
end PolynomialWigner
