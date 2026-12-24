import PolynomialWigner.OrdinaryResolventEvent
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

def schurQ₂ (a v b₁ M : ℝ) : ℝ := (d+1:ℝ)*schurRowConstant a v M*b₁
def schurE₂ (a v b₁ M : ℝ) : ℝ := (d+1:ℝ)*(schurPairHSConstant d a b₁ v M)^2
def schurQ₃ (a v b₁ M : ℝ) : ℝ := (d+1:ℝ)*schurRowConstant a v M*b₁*b₁*schurOperatorConstant a v
def schurE₃ (a v b₁ M : ℝ) : ℝ := (d+1:ℝ)*(schurPairHSConstant d a b₁ v M*b₁*schurOperatorConstant a v)^2

/-- The entire event required by the integrated moment proof is now
constructed from one undifferentiated resolvent event and the actual Schur
representation. Every derivative, pair, triple and source estimate has
already been proved by the imported construction. -/
def toActualMomentEvent (F : CanonicalMomentData P D E b)
    (W : WignerInput k β Ω μ) (η : ℕ → ℝ) (hη : ∀ N,0<η N)
    (hηone : ∀ N,0<N → η N≤1)
    (hweak : ∀ N : ℕ,0<N → 1≤(Real.sqrt N)^3*(η N)^2)
    (hsmall : ∀ᶠ N in atTop,η N<F.η₀)
    (m : ℕ) (ρ R a v b₁ M : ℝ) (ha : 0≤a) (hv : 0≤v) (hb₁ : 0≤b₁) (hM : 0≤M)
    (hSchur : UniformSchurControl P R a v)
    (hB : ∀ i,L2ActionBound (regularCoordinateFamily b i) b₁)
    (O : OrdinaryResolventEvent W P D E η R M ρ)
    (Crough : ℝ) (r : ℕ) (hCrough : 0≤Crough)
    (hrough : ∀ N,0<N → ∀ (z : EntryIndex k N → ℂ) (s : Bool) u w,
      ‖((P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) u w‖≤
        Crough*((N:ℝ)*entryNormEnvelope z)^r)
    (V : ℝ) (hV : 0≤V) (hvariance : ∀ N,0<N → ∀ r i,W.diagonalVarianceProfile N r i≤V)
    (Ac : ℝ) (hcut : ∀ CG,0≤CG → ActualCutBudget k d (2*((2*m+2)+1+3)) M F.K F.Pbound
      (schurQ₂ (d:=d) a v b₁ M) (schurE₂ (d:=d) a v b₁ M)
      (schurQ₃ (d:=d) a v b₁ M) (schurE₃ (d:=d) a v b₁ M) CG (Ac*(1+CG)) W.entryCumulantBudget) :
    ActualMomentEvent W P (fun N=>canonicalRegularFinFamily b E (η N) (hη N)) m 1 := by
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
  have hQ₂ : 0≤schurQ₂ (d:=d) a v b₁ M := by dsimp [schurQ₂,schurRowConstant]; positivity
  have hE₂ : 0≤schurE₂ (d:=d) a v b₁ M := by dsimp [schurE₂]; positivity
  have hE₃ : 0≤schurE₃ (d:=d) a v b₁ M := by dsimp [schurE₃]; positivity
  let good := fun N=>if η N<F.η₀ then O.good N else ∅
  have hg (N) (ω) (hω : ω∈good N) : η N<F.η₀ ∧ ω∈O.good N := by
    dsimp [good] at hω
    split_ifs at hω with hh
    · exact ⟨hh,hω⟩
    · exact False.elim hω
  have hwords (N) (hN : 0<N) (ω) (hω : ω∈good N) (j : CanonicalRegularFin d) :
      RegularWordCutBounds P (canonicalRegularFinFamily b E (η N) (hη N) j) (W.entryTuple N ω) M (η N)
      (regularTraceSize (fun j=>(canonicalRegularFinFamily b E (η N) (hη N) j).matrixValue P (fun r=>W.X N r ω)))
      (schurQ₂ (d:=d) a v b₁ M) (schurE₂ (d:=d) a v b₁ M)
      (schurQ₃ (d:=d) a v b₁ M) (schurE₃ (d:=d) a v b₁ M) := by
    have hh := canonicalRegularFinFamily_word_bounds P b (W.entryTuple N ω) hN R a v b₁ M E (η N)
      (hη N) (hηone N hN) ha hv hb₁ hM hSchur
      (by simpa only [W.hermitianMatricesFromEntries_entryTuple] using O.input N hN ω (hg N ω hω).2)
      hB (by simpa only [W.hermitianMatricesFromEntries_entryTuple] using O.single N hN ω (hg N ω hω).2) j
    simpa only [W.hermitianMatricesFromEntries_entryTuple] using hh
  refine {
    Crough := Crough
    K := F.K
    CB := F.CB
    P₀ := F.P₀
    M₀ := M
    CGs := (d+1:ℝ)*Real.sqrt (schurRowConstant a v M)
    CY := Real.sqrt (schurE₂ (d:=d) a v b₁ M)
    CT := 2*Real.sqrt (schurE₃ (d:=d) a v b₁ M)
    V := V
    A := (d+1:ℕ)
    r := r
    nonneg := ⟨hCrough,hK,hCB,hP₀,hM,by positivity,by positivity,by positivity,hV,by positivity⟩
    Ms := fun _ i=>boundarySign b (canonicalRegularIndex d i).1.1
    Mt := fun _ i=>boundarySign b (canonicalRegularIndex d i).1.2
    D := fun _ i=>F.solve i
    E := E
    η := η
    ε := fun N=>F.CE*(η N+(N:ℝ)^ρ/((N:ℝ)*η N))
    B := fun N=>F.B₀+F.B₁*(N:ℝ)^ρ/((N:ℝ)*(η N)^2)
    M := fun _=>M
    Q₂ := fun _=>schurQ₂ (d:=d) a v b₁ M
    E₂ := fun _=>schurE₂ (d:=d) a v b₁ M
    Q₃ := fun _=>schurQ₃ (d:=d) a v b₁ M
    E₃ := fun _=>schurE₃ (d:=d) a v b₁ M
    CG := fun N=>(N:ℝ)^ρ
    Ccut := fun N=>Ac*(1+(N:ℝ)^ρ)
    eta_pos := hη
    eta_le_one := hηone
    epsilon_nonneg := fun N=>mul_nonneg (zero_le_one.trans hCE)
      (add_nonneg (hη N).le (by have hp := hη N; positivity))
    B_nonneg := fun N=>add_nonneg hB₀ (by positivity)
    M_nonneg := fun _=>hM
    Q₂_nonneg := fun _=>hQ₂
    E₂_nonneg := fun _=>hE₂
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
    exact (hcut ((N:ℝ)^ρ) (by positivity)).mono_functional hM hK (norm_nonneg _)
      (F.functional_norm j) hQ₂ hE₂ (by positivity)
  · intro N hN ω hω j s ⟨u,i⟩ ⟨w,l⟩
    have hh := O.single N hN ω (hg N ω hω).2
      (if s then (canonicalRegularIndex d j).1.2 else (canonicalRegularIndex d j).1.1) i l
    have he := (matrix_entry_le_opNorm _ u w).trans hh
    cases s <;> exact he
  · intro N hN ω hω j s
    have hh := canonical_single_resolvent_energy P (fun r=>W.X N r ω) hN (W.hermitian N · ω)
      R a v M E (η N) (hη N) (hηone N hN) ha hM hSchur (O.input N hN ω (hg N ω hω).2)
      (O.single N hN ω (hg N ω hω).2 false)
      (if s then (canonicalRegularIndex d j).1.2 else (canonicalRegularIndex d j).1.1)
    cases s <;> exact hh
  · intro N hN ω hω j
    have hh := (hwords N hN ω hω j).pair_hs_scale (hη N)
      (zero_le_one.trans (one_le_regularTraceSize _)) hE₂
    simpa only [W.hermitianMatricesFromEntries_entryTuple] using hh
  · intro N hN ω hω j
    have hh := (hwords N hN ω hω j).first_trace_hs_scale (hη N)
      (zero_le_one.trans (one_le_regularTraceSize _)) hE₃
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
