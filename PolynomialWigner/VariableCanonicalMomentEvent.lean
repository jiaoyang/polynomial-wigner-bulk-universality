import PolynomialWigner.VariableOrdinaryResolventEvent
import PolynomialWigner.VariableActualMomentEvent
import PolynomialWigner.CanonicalMomentEvent
import PolynomialWigner.CanonicalMomentData
import PolynomialWigner.FiniteUniformGrowth
import PolynomialWigner.UniformActualCutBudget

/-! Actual E/D/H moment events constructed from original one-resolvent data. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000

namespace CanonicalMomentData
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {P : Pencil k d} {D : DysonData P} {E : ℝ} {b : BoundaryData d}

/-- The entire event required by the integrated moment proof is now
constructed from one undifferentiated resolvent event and the actual Schur
representation. Every derivative, pair, triple and source estimate has
already been proved by the imported construction. -/
def toVariableActualMomentEvent (F : CanonicalMomentData P D E b)
    (W : WignerInput k β Ω μ) (η : ℕ → ℝ) (hη : ∀ N,0<η N)
    (hηone : ∀ N,0<N → η N≤1)
    (hweak : ∀ N : ℕ,0<N → 1≤(Real.sqrt N)^3*(η N)^2)
    (hsmall : ∀ᶠ N in atTop,η N<F.η₀)
    (m : ℕ) (ρ b₁ M : ℝ) (R a v : ℕ → ℝ) (ha : ∀N,0≤a N) (hv : ∀N,0≤v N) (hb₁ : 0≤b₁) (hM : 0≤M)
    (hSchur : ∀N,0<N → UniformSchurControl P (R N) (a N) (v N))
    (hB : ∀ i,L2ActionBound (regularCoordinateFamily b i) b₁)
    (O : VariableOrdinaryResolventEvent W P D E η R M ρ)
    (Crough : ℝ) (r : ℕ) (hCrough : 0≤Crough)
    (hrough : ∀ N,0<N → ∀ (z : EntryIndex k N → ℂ) (s : Bool) u w,
      ‖((P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) u w‖≤
        Crough*((N:ℝ)*entryNormEnvelope z)^r)
    (V : ℝ) (hV : 0≤V) (hvariance : ∀ N,0<N → ∀ r i,W.diagonalVarianceProfile N r i≤V)
    (Ac : ℕ → ℝ) (hcut : ∀N, ActualCutBudget k d (2*((2*m+2)+1+3)) M F.K F.Pbound
      (schurQ₂ (d:=d) (a N) (v N) b₁ M) (schurE₂ (d:=d) (a N) (v N) b₁ M)
      (schurQ₃ (d:=d) (a N) (v N) b₁ M) (schurE₃ (d:=d) (a N) (v N) b₁ M)
      ((N:ℝ)^ρ) (Ac N) W.entryCumulantBudget) :
    VariableActualMomentEvent W P (fun N=>canonicalRegularFinFamily b E (η N) (hη N)) m 1 := by
  classical
  have hK := F.nonneg.1
  have hCB := F.nonneg.2.1
  have hP₀ := F.nonneg.2.2.1
  have hPb := F.nonneg.2.2.2.1
  have hBb := F.nonneg.2.2.2.2.1
  have hMb := F.nonneg.2.2.2.2.2.1
  have hr₀ := F.nonneg.2.2.2.2.2.2.1
  have hCE := F.nonneg.2.2.2.2.2.2.2.1
  have hB₀ := F.nonneg.2.2.2.2.2.2.2.2.1
  have hB₁ := F.nonneg.2.2.2.2.2.2.2.2.2
  have hQ₂ (N : ℕ) : 0≤schurQ₂ (d:=d) (a N) (v N) b₁ M := by have haN:=ha N; have hvN:=hv N; dsimp [schurQ₂,schurRowConstant]; positivity
  have hE₂ (N : ℕ) : 0≤schurE₂ (d:=d) (a N) (v N) b₁ M := by dsimp [schurE₂]; positivity
  have hE₃ (N : ℕ) : 0≤schurE₃ (d:=d) (a N) (v N) b₁ M := by dsimp [schurE₃]; positivity
  let good := fun N=>if η N<F.η₀ then O.good N else ∅
  have hg (N) (ω) (hω : ω∈good N) : η N<F.η₀ ∧ ω∈O.good N := by
    dsimp [good] at hω
    split_ifs at hω with hh
    · exact ⟨hh,hω⟩
    · exact False.elim hω
  have hwords (N) (hN : 0<N) (ω) (hω : ω∈good N) (j : CanonicalRegularFin d) :
      RegularWordCutBounds P (canonicalRegularFinFamily b E (η N) (hη N) j) (W.entryTuple N ω) M (η N)
      (regularTraceSize (fun j=>(canonicalRegularFinFamily b E (η N) (hη N) j).matrixValue P (fun r=>W.X N r ω)))
      (schurQ₂ (d:=d) (a N) (v N) b₁ M) (schurE₂ (d:=d) (a N) (v N) b₁ M)
      (schurQ₃ (d:=d) (a N) (v N) b₁ M) (schurE₃ (d:=d) (a N) (v N) b₁ M) := by
    have hh := canonicalRegularFinFamily_word_bounds P b (W.entryTuple N ω) hN (R N) (a N) (v N) b₁ M E (η N)
      (hη N) (hηone N hN) (ha N) (hv N) hb₁ hM (hSchur N hN)
      (by simpa only [W.hermitianMatricesFromEntries_entryTuple] using O.input N hN ω (hg N ω hω).2)
      hB (by simpa only [W.hermitianMatricesFromEntries_entryTuple] using O.single N hN ω (hg N ω hω).2) j
    simpa only [W.hermitianMatricesFromEntries_entryTuple] using hh
  refine {
    Crough := Crough
    K := F.K
    CB := F.CB
    P₀ := F.P₀
    M₀ := M
    CGs := fun N=>(d+1:ℝ)*Real.sqrt (schurRowConstant (a N) (v N) M)
    CY := fun N=>Real.sqrt (schurE₂ (d:=d) (a N) (v N) b₁ M)
    CT := fun N=>2*Real.sqrt (schurE₃ (d:=d) (a N) (v N) b₁ M)
    V := V
    A := (d+1:ℕ)
    r := r
    nonneg := ⟨hCrough,hK,hCB,hP₀,hM,by intro N; positivity,by intro N; positivity,by intro N; positivity,hV,by positivity⟩
    Ms := fun _ i=>boundarySign b (canonicalRegularIndex d i).1.1
    Mt := fun _ i=>boundarySign b (canonicalRegularIndex d i).1.2
    D := fun _ i=>F.solve i
    E := E
    η := η
    ε := fun N=>F.CE*(η N+(N:ℝ)^ρ/((N:ℝ)*η N))
    B := fun N=>F.B₀+F.B₁*(N:ℝ)^ρ/((N:ℝ)*(η N)^2)
    M := fun _=>M
    Q₂ := fun N=>schurQ₂ (d:=d) (a N) (v N) b₁ M
    E₂ := fun N=>schurE₂ (d:=d) (a N) (v N) b₁ M
    Q₃ := fun N=>schurQ₃ (d:=d) (a N) (v N) b₁ M
    E₃ := fun N=>schurE₃ (d:=d) (a N) (v N) b₁ M
    CG := fun N=>(N:ℝ)^ρ
    Ccut := Ac
    eta_pos := hη
    eta_le_one := hηone
    epsilon_nonneg := fun N=>mul_nonneg (zero_le_one.trans hCE)
      (add_nonneg (hη N).le (by have hp := hη N; positivity))
    B_nonneg := fun N=>add_nonneg hB₀ (by positivity)
    M_nonneg := fun _=>hM
    Q₂_nonneg := hQ₂
    E₂_nonneg := hE₂
    CG_nonneg := fun N=>Real.rpow_nonneg (Nat.cast_nonneg N) _
    weak_scale := hweak
    K_entries := F.K_entries
    K_norm := F.K_norm
    Ba_bound := fun _ i=>F.Ba_entries i
    Bb_bound := fun _ i=>F.Bb_entries i
    functional := F.functional
    rough := ?_
    dyson := fun _ _ i=>F.dyson i
    stable := fun _ _ i=>F.stable i
    variance := hvariance
    gap := ?_
    cut_budget := ?_
    good := good
    measurable_good := fun N=>by dsimp [good]; split_ifs; exact O.measurable_good N; exact MeasurableSet.empty
    tail := ordinary_event_tail_restrict μ O.good (fun N=>η N<F.η₀) O.tail hsmall
    single := ?_
    single_energy := ?_
    pair_energy := ?_
    first_trace_energy := ?_
    mean_pair := ?_
    averaged := ?_
    words := hwords
    offdiagonal := ?_ }
  · intro N hN j z s u w
    cases s
    · exact hrough N hN z (canonicalRegularIndex d j).1.1 u w
    · exact hrough N hN z (canonicalRegularIndex d j).1.2 u w
  · intro N hN j
    rw [canonicalRegularFinFamily_zs,schurSignedParameter_eq_signedSpectralPoint,
      norm_signedSpectralPoint_sub E (η N) (hη N).le]
  · intro N j
    exact (hcut N).mono_functional hM hK (norm_nonneg _)
      (F.functional_norm j) (hQ₂ N) (hE₂ N) (by positivity)
  · intro N hN ω hω j s ⟨u,i⟩ ⟨w,l⟩
    have hh := O.single N hN ω (hg N ω hω).2
      (if s then (canonicalRegularIndex d j).1.2 else (canonicalRegularIndex d j).1.1) i l
    have he := (matrix_entry_le_opNorm _ u w).trans hh
    cases s <;> exact he
  · intro N hN ω hω j s
    have hh := canonical_single_resolvent_energy P (fun r=>W.X N r ω) hN (W.hermitian N · ω)
      (R N) (a N) (v N) M E (η N) (hη N) (hηone N hN) (ha N) hM (hSchur N hN) (O.input N hN ω (hg N ω hω).2)
      (O.single N hN ω (hg N ω hω).2 false)
      (if s then (canonicalRegularIndex d j).1.2 else (canonicalRegularIndex d j).1.1)
    cases s <;> exact hh
  · intro N hN ω hω j
    have hh := (hwords N hN ω hω j).pair_hs_scale (hη N)
      (zero_le_one.trans (one_le_regularTraceSize _)) (hE₂ N)
    simpa only [W.hermitianMatricesFromEntries_entryTuple] using hh
  · intro N hN ω hω j
    have hh := (hwords N hN ω hω j).first_trace_hs_scale (hη N)
      (zero_le_one.trans (one_le_regularTraceSize _)) (hE₃ N)
    simpa only [W.hermitianMatricesFromEntries_entryTuple] using hh
  · intro N hN ω hω j
    exact F.mean N hN (fun r=>W.X N r ω) (W.hermitian N · ω) (η N) ((N:ℝ)^ρ) (hη N)
      (hg N ω hω).1 (by positivity) (O.averaged N hN ω (hg N ω hω).2) j
  · intro N hN ω hω j s
    let σ := if s then (canonicalRegularIndex d j).1.2 else (canonicalRegularIndex d j).1.1
    have hz := norm_signedSpectralPoint_sub E (η N) (hη N).le (!σ)
    rw [←schurSignedParameter_eq_signedSpectralPoint] at hz
    have hi := abs_im_signedSpectralPoint E (η N) (hη N).le (!σ)
    rw [←schurSignedParameter_eq_signedSpectralPoint] at hi
    have hlocal := O.averaged N hN ω (hg N ω hω).2 (schurSignedParameter E (η N) σ)
      (by rw [hz]; linarith [hη N]) (by rw [hi]; linarith [hη N])
    rw [hi] at hlocal
    have hh := averaged_boundary_error P D E b (fun r=>W.X N r ω) (η N)
      ((N:ℝ)^ρ/((N:ℝ)*η N)) F.CE σ hlocal (F.boundary (η N) (hη N) (hg N ω hω).1 σ)
    have hn : 0≤(N:ℝ)^ρ/((N:ℝ)*η N) := by have hp := hη N; positivity
    have hle : (N:ℝ)^ρ/((N:ℝ)*η N)+F.CE*η N≤F.CE*(η N+(N:ℝ)^ρ/((N:ℝ)*η N)) := by
      nlinarith only [hCE,hn]
    have hfinal := hh.trans hle
    cases s <;> exact hfinal
  · intro N hN ω hω j s i l hil
    rw [W.hermitianMatricesFromEntries_entryTuple]
    have hh := O.offdiagonal N hN ω (hg N ω hω).2
      (if s then (canonicalRegularIndex d j).1.2 else (canonicalRegularIndex d j).1.1) i l hil
    cases s <;> exact hh

end CanonicalMomentData
end PolynomialWigner
