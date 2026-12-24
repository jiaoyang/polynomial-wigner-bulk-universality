import PolynomialWigner.VariableCanonicalMomentEvent
import PolynomialWigner.VariableMomentDomination
import PolynomialWigner.CanonicalScaledMomentEvent
import PolynomialWigner.CutoffActualBudget

/-! The actual canonical moment event with a proved Wigner input cutoff.
Every Schur and cut coefficient receives an arbitrarily small power of N;
the only probabilistic premise is the ordinary resolvent estimate event. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000

/-- Polynomial Schur control is deterministic and uniform in physical size. -/
def PolynomialSchurControl {k d : ℕ} (P : Pencil k d) : Prop :=
  ∃a v : ℝ → ℝ, (∀R,0≤a R) ∧ (∀R,0≤v R) ∧
    CutoffPolynomialBound a ∧ CutoffPolynomialBound v ∧
    ∀R : ℝ,1≤R → UniformSchurControl P R (a R) (v R)

namespace CanonicalMomentData
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {P : Pencil k d} {D : DysonData P} {E : ℝ} {b : BoundaryData d}

/-- This constructor derives its input cutoff from the original Wigner
hypotheses and chooses the exponent after the requested moment loss. -/
theorem exists_variable_scaled_event (F : CanonicalMomentData P D E b)
    (W : WignerInput k β Ω μ) [IsProbabilityMeasure μ]
    (η : ℕ → ℝ) (hη : ∀N,0<η N) (hηone : ∀N,0<N → η N≤1)
    (hweak : ∀N : ℕ,0<N → 1≤(Real.sqrt N)^3*(η N)^2)
    (hscale : ∀ᶠ N : ℕ in atTop,(N:ℝ)^(-(2/3:ℝ))≤η N ∧
      η N≤1/(4*(F.leadingThreshold+1)) ∧ η N<F.η₀)
    (b₁ M : ℝ) (hb₁ : 0≤b₁) (hM : 0≤M) (hSchur : PolynomialSchurControl P)
    (hB : ∀i,L2ActionBound (regularCoordinateFamily b i) b₁)
    (hO : ∀ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEstimateEvent W P D E η M ρ))
    (Crough : ℝ) (r : ℕ) (hCrough : 0≤Crough)
    (hrough : ∀N,0<N → ∀(z : EntryIndex k N → ℂ) (s : Bool) u w,
      ‖((P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) u w‖≤
        Crough*((N:ℝ)*entryNormEnvelope z)^r)
    (m : ℕ) (δ : ℝ) (hδ : 0<δ) :
    Nonempty (VariableScaledMomentEvent W P
      (fun N=>canonicalRegularFinFamily b E (η N) (hη N)) m δ F.leadingThreshold) := by
  classical
  obtain ⟨a,v,ha,hv,hag,hvg,hSchur⟩ := hSchur
  rcases F.nonneg with ⟨hK,hCB,hP₀,hPb,hBb,hMb,hr₀,hCE,hB₀,hB₁⟩
  obtain ⟨hQ₂,hE₂,hQ₃,hE₃,hGs,hY,hT⟩ := canonicalSchurConstants_cutoffPolynomialBound hag hvg d b₁ M
  have hid : CutoffPolynomialBound (fun R : ℝ=>R) := ⟨1,zero_le_one,1,fun R hR=>by simp [abs_of_nonneg (zero_le_one.trans hR)]⟩
  obtain ⟨Ac,hAc,hcut⟩ := exists_actualCutBudget_cutoffPolynomialBound k d (2*((2*m+2)+1+3)) M F.K F.Pbound
    (fun R=>schurQ₂ (d:=d) (a R) (v R) b₁ M) (fun R=>schurE₂ (d:=d) (a R) (v R) b₁ M)
    (fun R=>schurQ₃ (d:=d) (a R) (v R) b₁ M) (fun R=>schurE₃ (d:=d) (a R) (v R) b₁ M)
    (fun R=>R) W.entryCumulantBudget hQ₂ hE₂ hQ₃ hE₃ hid
  let packet : Fin 5 → ℝ → ℝ := fun i R=>
    ![R,(d+1:ℝ)*Real.sqrt (schurRowConstant (a R) (v R) M),
      Real.sqrt (schurE₂ (d:=d) (a R) (v R) b₁ M),
      2*Real.sqrt (schurE₃ (d:=d) (a R) (v R) b₁ M),
      nonlinearCutConstant m (Fintype.card (CanonicalRegularIndex d)) (2*((2*m+2)+1+3)) (Ac R)] i
  have hpacket (i : Fin 5) : CutoffPolynomialBound (packet i) := by
    fin_cases i
    · exact hid
    · exact hGs
    · exact hY
    · exact hT
    · exact nonlinearCutConstant_cutoffPolynomialBound m _ _ hAc
  obtain ⟨ρ,hρ,hsmallconstants⟩ := CutoffPolynomialBound.finite_rpow_loss packet hpacket hδ
  obtain ⟨O₀⟩ := hO ρ hρ
  let O := O₀.withInputCutoff ρ hρ
  obtain ⟨V,hV,hvariance⟩ := W.diagonalVarianceProfile_uniform_bound
  have hsmall : ∀ᶠ N in atTop,η N<F.η₀ := hscale.mono (fun N h=>h.2.2)
  let H := F.toVariableActualMomentEvent W η hη hηone hweak hsmall m ρ b₁ M
    (fun N=>(N:ℝ)^ρ) (fun N=>a ((N:ℝ)^ρ)) (fun N=>v ((N:ℝ)^ρ))
    (fun N=>ha _) (fun N=>hv _) hb₁ hM
    (fun N hN=>hSchur _ (Real.one_le_rpow (by exact_mod_cast hN) hρ.le)) hB O
    Crough r hCrough hrough V hV hvariance (fun N=>Ac ((N:ℝ)^ρ)) (fun N=>hcut _)
  refine ⟨{
    event := H
    Pbound := F.Pbound
    Bbound := F.Bbound
    Mbound := F.Mbound
    B₀ := F.B₀
    B₁ := F.B₁
    Ch := 1
    CE := F.CE
    nonneg := ⟨hPb,hBb,hMb,hB₀,hB₁,zero_le_one,zero_le_one.trans hCE⟩
    functional_norm := fun _ i=>F.functional_norm i
    Ba_norm := fun _ i=>F.Ba_norm i
    Mt_norm := fun _ i=>F.Mt_norm i
    leading_constant := le_rfl
    scale := ?_ }⟩
  filter_upwards [hscale,hsmallconstants] with N hs hc
  have hpow : (N:ℝ)^ρ≤(N:ℝ)^δ := by simpa [packet,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ρ)] using hc 0
  refine ⟨hs.1,hs.2.1,?_,?_,?_,?_,?_,?_⟩
  · change F.CE*(η N+(N:ℝ)^ρ/((N:ℝ)*η N))≤F.CE*(η N+(N:ℝ)^δ/((N:ℝ)*η N))
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (div_le_div_of_nonneg_right hpow (by have hp:=hη N; positivity)) _) (zero_le_one.trans hCE)
  · change F.B₀+F.B₁*(N:ℝ)^ρ/((N:ℝ)*(η N)^2)≤F.B₀+F.B₁*(N:ℝ)^δ/((N:ℝ)*(η N)^2)
    exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB₁) (by positivity)) _
  · exact (le_abs_self _).trans (by simpa only [one_mul,packet,Matrix.cons_val_succ,Matrix.cons_val_zero] using hc 4)
  · exact (le_abs_self _).trans (by simpa only [packet,Matrix.cons_val_succ,Matrix.cons_val_zero] using hc 1)
  · exact (le_abs_self _).trans (by simpa only [packet,Matrix.cons_val_succ,Matrix.cons_val_zero] using hc 2)
  · exact (le_abs_self _).trans (by simpa only [packet,Matrix.cons_val_succ,Matrix.cons_val_zero] using hc 3)

end CanonicalMomentData
end PolynomialWigner
