import PolynomialWigner.UniformFactorMoments
import PolynomialWigner.FactorProductIntegrability

/-! The effective-degree moment estimate for genuine conditional-centered
factors, uniformly in spectral parameter, labels, and finite deleted sets. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local instance uniformCenteredFactorMomentsMeasurableMatrix {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
local instance uniformCenteredFactorMomentsBorelMatrix {m n : Type*} [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))
namespace FluctuationWord
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

 theorem FactorSpectralIndex.inverse_size_le_height {E δ γ : ℝ} {L q N : ℕ}
    (j : FactorSpectralIndex E δ γ L q N) (hγ : 0≤γ) : ((N+1:ℕ):ℝ)⁻¹≤|j.z.im| := by
  have hn1 : (1:ℝ)≤(N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hh := Real.rpow_le_rpow_of_exponent_le hn1 (show (-1:ℝ)≤γ-1 by linarith)
  simpa only [Real.rpow_neg_one] using hh.trans j.lower_height

 theorem uniform_centeredFactor_moments
    (W : WignerInput k β Ω μ) (P : Pencil k d) (D : DysonData P)
    {p : NCPolynomial k} (hP : P.Realizes p) (E δ Q : ℝ) (hQ : 0≤Q)
    (hLaw : FiniteMinorOrdinaryLaw W P D E δ Q)
    (hQz : ∀z : ℂ,|z.re-E|≤δ→0 < |z.im|→|z.im|≤1→‖(D.M z)⁻¹‖≤Q)
    (φ : InternalMatrix d →+ ℂ) (hφm : Measurable φ)
    (K : ℝ) (hK : 0≤K) (hφ : ∀A,‖φ A‖≤K*‖A‖)
    (A : ℝ) (hA : 0≤A) (m : ℕ)
    (hAtom : ∀N : ℕ,∀z : ℂ,|z.re-E|≤δ→((N+1:ℕ):ℝ)⁻¹≤|z.im|→|z.im|≤1→
      ∀x b,‖coordinateAtom P z b x‖≤A*scaledEntryEnvelope (N+1) x^m)
    (L q : ℕ) {γ ε : ℝ} (hγ : 0 < γ) (hγone : γ≤1) (hε : 0 < ε)
    (r : ℕ) (hr : 0 < r) :
    ∀ᶠN : ℕ in atTop,∀j : FactorSpectralIndex E δ γ L q N,
      (∫x,‖centeredFactor (W.entryMarginal (N+1)) P j.z φ j.factor x‖^r
        ∂Measure.pi (W.entryMarginal (N+1))) ≤
        ((N+1:ℕ):ℝ)^ε*(1/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt |j.z.im|))^(r*j.factor.degree) := by
  have hh := uniform_adjustedFactor_moments W P D hP E δ Q hQ hLaw hQz φ hφm K hK hφ
    A hA m hAtom L q hγ hγone (half_pos hε) r hr
  have hconst := (tendsto_add_atTop_nat 1).eventually
    (eventually_constant_le_nat_rpow ((2:ℝ)^r) (ε/2) (half_pos hε))
  filter_upwards [hh,hconst] with N hN hc
  intro j
  have hjAtom := hAtom N j.z j.real_bound (j.inverse_size_le_height hγ.le) j.upper_height
  have hjQ := hQz j.z j.real_bound (abs_pos.mpr j.im_ne_zero) j.upper_height
  have hraw := rawFactor_allNormMoments_of_growth W P j.z φ hφm K A hK hA hφ m hjAtom j.factor
  have hadj := adjustedFactor_allNormMoments_of_growth W P D j.z φ hφm K A Q hK hA hQ hφ hjQ m hjAtom j.factor
  have hc0 := integral_centeredFactor_pow_le_adjusted (W.entryMarginal (N+1)) P D j.z φ j.factor r hr
    hraw.1 (hadj.2 r hr)
  rw [W.integral_entryProduct_real (N+1) _
    ((measurable_adjustedRawFactor P D j.z φ hφm j.factor).norm.pow_const r)] at hc0
  apply hc0.trans ((mul_le_mul_of_nonneg_left (hN j) (by positivity)).trans ?_)
  calc
    (2:ℝ)^r*(((N+1:ℕ):ℝ)^(ε/2)*(1/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt |j.z.im|))^(r*j.factor.degree)) ≤
      ((N+1:ℕ):ℝ)^(ε/2)*(((N+1:ℕ):ℝ)^(ε/2)*(1/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt |j.z.im|))^(r*j.factor.degree)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [←mul_assoc,←Real.rpow_add (by positivity : (0:ℝ)<(N+1:ℕ))]
      congr 2
      ring

end FluctuationWord
end PolynomialWigner
