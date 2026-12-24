import PolynomialWigner.RealPowerUniformDenominators
import PolynomialWigner.PolynomialSchurOrdinaryLaw
import PolynomialWigner.SchurFamilyCounting
import PolynomialWigner.CompactMicroscopicContractions

/-! All real-exponent statements of Lemma 3.3 for the actual polynomial
 Wigner eigenvalues. The only regularity hypothesis is Condition R for the
 constructed physical Dyson branch; local-law and counting inputs are proved. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
local notation "D" => FockSchurRealization.dysonData (S.fockSchurRealization hp)
local notation "x" => fun N ω=>polynomialMatrixEigenvalues p hp
  (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω)

/-- Literal (3.8), all real q>1, simultaneously over every cutoff t≥N⁻¹. -/
theorem polynomialSchur_inverseRealPowerTail_uniform
    (E q : ℝ) (hR : ConditionR D E) (hq : 1<q) :
    ∀ε A : ℝ,0<ε → 0<A → ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃t : ℝ,1/(N:ℝ)≤t ∧
        (N:ℝ)^ε*t^(1-q)<normalizedInverseRealPowerTail (x N ω) E t q}≤
        ENNReal.ofReal ((N:ℝ)^(-A)) := by
  exact normalizedInverseRealPowerTail_uniform_stochasticallyDominated x E q hq
    ((S.polynomialSchurFamily hp).particleDensityBudget_stochasticallyDominated W
      (S.realizes hp) D (S.fockSchurRealization hp).upperHolomorphic
      (S.physical_limit hp) E hR hp)

/-- Literal (3.7), all real q≥2, with one exceptional event for the entire
 compact spectral-parameter set. -/
theorem polynomialSchur_microscopic_real_power_uniform
    (E σ q : ℝ) (hR : ConditionR D E) (hσ : 0<σ) (hq : 2≤q)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) :
    ∀ε A : ℝ,0<ε → 0<A → ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃w∈K,(N:ℝ)^ε*(N:ℝ)^q<
        ∑i,‖((x N ω i:ℂ)-spectralParameter N E σ w)⁻¹‖^q}≤
        ENNReal.ofReal ((N:ℝ)^(-A)) := by
  obtain ⟨R,m,hRad,hm,hgeom⟩ := compact_offReal_parameter_geometry K hK hoff
  have hc := (S.polynomialSchurFamily hp).particleDensityBudget_stochasticallyDominated W
    (S.realizes hp) D (S.fockSchurRealization hp).upperHolomorphic
    (S.physical_limit hp) E hR hp
  intro ε A hε hA
  filter_upwards [microscopic_real_reciprocal_power_uniform_of_densityBudget x E σ R m q
    hσ hRad hm hq hc ε A hε hA] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨w,hw,hbad⟩
  exact ⟨w,(hgeom w hw).1,(hgeom w hw).2,hbad⟩

/-- The sequence formulation follows from the same compact-uniform event,
 even if the parameter is chosen depending on the matrix realization. -/
theorem polynomialSchur_microscopic_real_power_stochasticallyDominated
    (E σ q : ℝ) (hR : ConditionR D E) (hσ : 0<σ) (hq : 2≤q)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0)
    (w : ℕ → Ω → K) :
    StochasticallyDominated μ
      (fun N ω=>∑i,‖((x N ω i:ℂ)-spectralParameter N E σ (w N ω))⁻¹‖^q)
      (fun N=>(N:ℝ)^q) := by
  constructor
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact Real.rpow_pos_of_pos (by exact_mod_cast hN) q
  · intro ε A hε hA
    filter_upwards [W.polynomialSchur_microscopic_real_power_uniform S hp E σ q hR hσ hq
      K hK hoff ε A hε hA] with N hN
    apply (measure_mono ?_).trans hN
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hnon : 0≤∑i,‖((x N ω i:ℂ)-spectralParameter N E σ (w N ω))⁻¹‖^q :=
      Finset.sum_nonneg fun i _=>Real.rpow_nonneg (norm_nonneg _) q
    rw [abs_of_nonneg hnon] at hω
    exact ⟨w N ω,(w N ω).property,hω⟩

end WignerInput
end PolynomialWigner
