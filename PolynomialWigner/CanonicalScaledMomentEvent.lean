import PolynomialWigner.CanonicalMomentEvent
import PolynomialWigner.ActualMomentDomination

/-! Arbitrary stochastic losses for the actual canonical moment construction. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000
namespace CanonicalMomentData
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {P : Pencil k d} {D : DysonData P} {E : ℝ} {b : BoundaryData d}

/-- This absorption threshold depends only on the fixed deterministic
regular family and its actual transposed stability solutions. -/
def leadingThreshold (F : CanonicalMomentData P D E b) : ℝ :=
  (1+F.CE)*((Fintype.card (CanonicalRegularIndex d):ℝ)*F.Pbound*((d+1:ℕ):ℝ)*
    (2*(∑ r,‖P.K r‖^2)+‖distinguished d‖))

theorem leadingThreshold_nonneg (F : CanonicalMomentData P D E b) : 0≤F.leadingThreshold := by
  rcases F.nonneg with ⟨_,_,_,hP,_,_,_,hCE,_,_⟩
  dsimp [leadingThreshold]
  positivity

/-- The smaller one-resolvent loss is chosen after the moment order. The
actual nonlinear cut budget then costs at most the prescribed N^delta. -/
theorem exists_scaled_event (F : CanonicalMomentData P D E b)
    (W : WignerInput k β Ω μ) (η : ℕ → ℝ) (hη : ∀ N,0<η N)
    (hηone : ∀ N,0<N → η N≤1)
    (hweak : ∀ N : ℕ,0<N → 1≤(Real.sqrt N)^3*(η N)^2)
    (hscale : ∀ᶠ N : ℕ in atTop,(N:ℝ)^(-(2/3:ℝ))≤η N ∧
      η N≤1/(4*(F.leadingThreshold+1)) ∧ η N<F.η₀)
    (R a v b₁ M : ℝ) (ha : 0≤a) (hv : 0≤v) (hb₁ : 0≤b₁) (hM : 0≤M)
    (hSchur : UniformSchurControl P R a v)
    (hB : ∀ i,L2ActionBound (regularCoordinateFamily b i) b₁)
    (hO : ∀ ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEvent W P D E η R M ρ))
    (Crough : ℝ) (r : ℕ) (hCrough : 0≤Crough)
    (hrough : ∀ N,0<N → ∀ (z : EntryIndex k N → ℂ) (s : Bool) u w,
      ‖((P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) u w‖≤
        Crough*((N:ℝ)*entryNormEnvelope z)^r)
    (m : ℕ) (δ : ℝ) (hδ : 0<δ) :
    Nonempty (ScaledActualMomentEvent W P (fun N=>canonicalRegularFinFamily b E (η N) (hη N))
      m δ F.leadingThreshold) := by
  classical
  rcases F.nonneg with ⟨hK,hCB,hP₀,hPb,hBb,hMb,hr₀,hCE,hB₀,hB₁⟩
  let ρ := δ/((2*m+4:ℕ):ℝ)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρδ : ρ≤δ := div_le_self hδ.le (by exact_mod_cast (show 1≤2*m+4 by omega))
  obtain ⟨O⟩ := hO ρ hρ
  obtain ⟨V,hV,hvariance⟩ := W.diagonalVarianceProfile_uniform_bound
  obtain ⟨Ac,hAc,hcut⟩ := exists_actualCutBudget_linear_growth k d (2*((2*m+2)+1+3)) M F.K F.Pbound
    (schurQ₂ (d:=d) a v b₁ M) (schurE₂ (d:=d) a v b₁ M)
    (schurQ₃ (d:=d) a v b₁ M) (schurE₃ (d:=d) a v b₁ M) W.entryCumulantBudget hM hK hPb
  have hsmall : ∀ᶠ N in atTop,η N<F.η₀ := hscale.mono (fun N h=>h.2.2)
  let H := F.toActualMomentEvent W η hη hηone hweak hsmall m ρ R a v b₁ M ha hv hb₁ hM
    hSchur hB O Crough r hCrough hrough V hV hvariance Ac hcut
  let Ch := nonlinearCutConstant m (Fintype.card (CanonicalRegularIndex d)) (2*((2*m+2)+1+3)) (2*Ac)
  have hCh : 0≤Ch := nonlinearCutConstant_nonneg _ _ _ _ (by linarith)
  refine ⟨{
    event := H
    Pbound := F.Pbound
    Bbound := F.Bbound
    Mbound := F.Mbound
    B₀ := F.B₀
    B₁ := F.B₁
    Ch := Ch
    CE := F.CE
    nonneg := ⟨hPb,hBb,hMb,hB₀,hB₁,hCh,zero_le_one.trans hCE⟩
    functional_norm := fun _ i=>F.functional_norm i
    Ba_norm := fun _ i=>F.Ba_norm i
    Mt_norm := fun _ i=>F.Mt_norm i
    leading_constant := le_rfl
    scale := ?_ }⟩
  filter_upwards [hscale,eventually_ge_atTop 1] with N hs hN
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN
  have hpow : (N:ℝ)^ρ≤(N:ℝ)^δ := Real.rpow_le_rpow_of_exponent_le hNr hρδ
  refine ⟨hs.1,hs.2.1,?_,?_,?_⟩
  · change F.CE*(η N+(N:ℝ)^ρ/((N:ℝ)*η N))≤F.CE*(η N+(N:ℝ)^δ/((N:ℝ)*η N))
    have hp := hη N
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (div_le_div_of_nonneg_right hpow (by positivity)) _) (zero_le_one.trans hCE)
  · change F.B₀+F.B₁*(N:ℝ)^ρ/((N:ℝ)*(η N)^2)≤F.B₀+F.B₁*(N:ℝ)^δ/((N:ℝ)*(η N)^2)
    exact add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hB₁) (by positivity)) _
  · exact nonlinearCutConstant_rpow_loss m (Fintype.card (CanonicalRegularIndex d))
      (2*((2*m+2)+1+3)) N Ac δ (zero_le_one.trans hAc) hN hδ.le

/-- Proposition 3.4 for the actual canonical regular traces, conditional
only on the original one-resolvent local-law event and deterministic
Schur/regularity data that are supplied for the actual minimal pencil. -/
theorem stochasticallyDominated (F : CanonicalMomentData P D E b)
    (W : WignerInput k β Ω μ) [IsProbabilityMeasure μ]
    (p : NCPolynomial k) (hP : P.Realizes p)
    (η : ℕ → ℝ) (hη : ∀ N,0<η N)
    (hηone : ∀ N,0<N → η N≤1)
    (hweak : ∀ N : ℕ,0<N → 1≤(Real.sqrt N)^3*(η N)^2)
    (hscale : ∀ᶠ N : ℕ in atTop,(N:ℝ)^(-(2/3:ℝ))≤η N ∧
      η N≤1/(4*(F.leadingThreshold+1)) ∧ η N<F.η₀)
    (R a v b₁ M : ℝ) (ha : 0≤a) (hv : 0≤v) (hb₁ : 0≤b₁) (hM : 0≤M)
    (hSchur : UniformSchurControl P R a v)
    (hB : ∀ i,L2ActionBound (regularCoordinateFamily b i) b₁)
    (hO : ∀ ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEvent W P D E η R M ρ))
    (Crough : ℝ) (r : ℕ) (hCrough : 0≤Crough)
    (hrough : ∀ N,0<N → ∀ (z : EntryIndex k N → ℂ) (s : Bool) u w,
      ‖((P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) u w‖≤
        Crough*((N:ℝ)*entryNormEnvelope z)^r) :
    StochasticallyDominated μ
      (fun N ω=>regularTraceSize (fun j=>(canonicalRegularFinFamily b E (η N) (hη N) j).matrixValue P
        (fun r=>W.X N r ω))) (fun _=>1) := by
  apply W.actualTraceSize_stochasticallyDominated_of_scaled_events P p hP _ F.leadingThreshold
    F.leadingThreshold_nonneg
  intro m δ hδ _hδsmall
  exact F.exists_scaled_event W η hη hηone hweak hscale R a v b₁ M ha hv hb₁ hM hSchur hB hO
    Crough r hCrough hrough m δ hδ

end CanonicalMomentData
end PolynomialWigner
