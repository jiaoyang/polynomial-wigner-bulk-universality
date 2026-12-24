import PolynomialWigner.FluctuationFactorScale
import PolynomialWigner.FluctuationFactorGrowth
import PolynomialWigner.ShiftedGoodEventMoments
import PolynomialWigner.FluctuationSourceLaw

/-! Uniform sharp moments for actual row-centered resolvent factors. The
only probabilistic inputs are the proved sharp-minor event and polynomial
rough bounds; conditional centering retains the effective degree. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local instance uniformFactorMomentsMeasurableMatrix {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
local instance uniformFactorMomentsBorelMatrix {m n : Type*} [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))
namespace FluctuationWord
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P}

structure FactorSpectralIndex (E δ γ : ℝ) (L q N : ℕ) where
  z : ℂ
  factor : Factor (Fin (N+1))
  real_bound : |z.re-E| ≤ δ
  lower_height : ((N+1:ℕ):ℝ)^(γ-1) ≤ |z.im|
  upper_height : |z.im| ≤ 1
  valid : ∀b∈factor.word,b.Valid
  deleted_bound : ∀b∈factor.word,b.deletedLabels.card ≤ q
  length_bound : factor.word.length ≤ L
  primitive : PrimitiveAtZero factor

 theorem FactorSpectralIndex.im_ne_zero {E δ γ : ℝ} {L q N : ℕ}
    (j : FactorSpectralIndex E δ γ L q N) : j.z.im≠0 :=
  abs_pos.mp ((Real.rpow_pos_of_pos (by positivity : (0:ℝ)<(N+1:ℕ)) _).trans_le j.lower_height)

 theorem FactorSpectralIndex.degree_bound {E δ γ : ℝ} {L q N : ℕ}
    (j : FactorSpectralIndex E δ γ L q N) : j.factor.degree ≤ max 1 L :=
  j.factor.degree_le_max_length.trans (max_le_max_left _ j.length_bound)

 theorem uniform_adjustedFactor_moments
    (W : WignerInput k β Ω μ) (P : Pencil k d) (D : DysonData P)
    {p : NCPolynomial k} (hP : P.Realizes p) (E δ Q : ℝ) (hQ : 0≤Q)
    (hLaw : FiniteMinorOrdinaryLaw W P D E δ Q)
    (hQz : ∀z : ℂ,|z.re-E|≤ δ →0 < |z.im| →|z.im| ≤ 1 →‖(D.M z)⁻¹‖≤Q)
    (φ : InternalMatrix d →+ ℂ) (hφm : Measurable φ)
    (K : ℝ) (hK : 0≤K) (hφ : ∀A,‖φ A‖≤K*‖A‖)
    (A : ℝ) (hA : 0≤A) (m : ℕ)
    (hAtom : ∀N : ℕ,∀z : ℂ,|z.re-E|≤ δ →((N+1:ℕ):ℝ)⁻¹≤|z.im| →|z.im| ≤ 1 →
      ∀x b,‖coordinateAtom P z b x‖≤A*scaledEntryEnvelope (N+1) x^m)
    (L q : ℕ) {γ ε : ℝ} (hγ : 0 < γ) (hγone : γ≤1) (hε : 0 < ε)
    (r : ℕ) (hr : 0 < r) :
    ∀ᶠN : ℕ in atTop,∀j : FactorSpectralIndex E δ γ L q N,
      (∫ω,‖adjustedRawFactor P D j.z φ j.factor (W.entryTuple (N+1) ω)‖^r ∂μ) ≤
        ((N+1:ℕ):ℝ)^ε*(1/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt |j.z.im|))^(r*j.factor.degree) := by
  let B : ℕ := max 1 L
  have hB : 0 < B := by dsimp [B]; omega
  let C := K*(((d+1:ℝ)*(1+A))^L+Q)
  have hC : 0≤C := by dsimp [C]; positivity
  let m' := m*L
  let C' := C^(2*r)*(((k:ℝ)+1)^(m'*(2*r))*(1+(k:ℝ)*W.entryMomentConstant (m'*(2*r))))
  have hC' : 0≤C' := by
    have hmom := W.entryMomentConstant_nonneg (m'*(2*r))
    dsimp [C']; positivity
  let b : ℕ := 3*(m'*(2*r))+2
  let F := fun N (j : FactorSpectralIndex E δ γ L q N) ω=>
    adjustedRawFactor P D j.z φ j.factor (W.entryTuple (N+1) ω)
  let a := fun N (j : FactorSpectralIndex E δ γ L q N)=>
    (1/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt |j.z.im|))^j.factor.degree
  let G := fun e N=>sharpMinorGood W P D E δ Q q γ (e/(2*(B:ℝ))) (N+1)
  have hrough : ∀ᶠN : ℕ in atTop,∀j : FactorSpectralIndex E δ γ L q N,
      Measurable (F N j) ∧ Integrable (fun ω=>‖F N j ω‖^(2*r)) μ ∧
        (∫ω,‖F N j ω‖^(2*r) ∂μ) ≤ C'*((N+1:ℕ):ℝ)^(b:ℝ) := by
    apply Eventually.of_forall
    intro N j
    have hn : (0:ℝ)<(N+1:ℕ) := by positivity
    have hn1 : (1:ℝ)≤(N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    have him : ((N+1:ℕ):ℝ)⁻¹≤|j.z.im| := by
      have hh := Real.rpow_le_rpow_of_exponent_le hn1 (show (-1:ℝ)≤γ-1 by linarith)
      simpa only [Real.rpow_neg_one] using hh.trans j.lower_height
    have hmeas := measurable_adjustedRawFactor P D j.z φ hφm j.factor
    have hgrowth := adjustedRawFactor_growth P D j.z A K Q hA hK hQ m L
      (hAtom N j.z j.real_bound him j.upper_height) φ hφ
      (hQz j.z j.real_bound (abs_pos.mpr j.im_ne_zero) j.upper_height) j.factor j.length_bound
    have hh := W.tuple_norm_moment_of_scaledEnvelope_bound (N+1) (Nat.succ_pos N)
      _ hmeas C hC m' hgrowth (2*r)
    refine ⟨hmeas.comp (W.measurable_entryTuple (N+1)),hh.1,?_⟩
    simpa only [F,C',b,m',Real.rpow_natCast] using hh.2
  have hscale : ∀ᶠN : ℕ in atTop,∀j : FactorSpectralIndex E δ γ L q N,
      ((N+1:ℕ):ℝ)^(-(B:ℝ)) ≤ a N j := by
    apply Eventually.of_forall
    intro N j
    exact fluctuation_scale_lower (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
      (abs_pos.mpr j.im_ne_zero) j.upper_height _ _ j.degree_bound
  have htail : ∀e s : ℝ,0 < e→0 < s→∀ᶠN : ℕ in atTop,
      μ (G e N)ᶜ≤ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) := by
    intro e s he hs
    have hBR : (0:ℝ)<B := by exact_mod_cast hB
    exact (tendsto_add_atTop_nat 1).eventually (hLaw q γ hγ hγone
      (e/(2*(B:ℝ))) (by positivity) s hs)
  have hgood : ∀e : ℝ,0 < e→∀ᶠN : ℕ in atTop,∀j : FactorSpectralIndex E δ γ L q N,∀ω∈G e N,
      ‖F N j ω‖≤((N+1:ℕ):ℝ)^e*a N j := by
    intro e he
    filter_upwards [factor_loss_absorption B hB (K*(((d+1:ℝ)*(1+2*Q))^L+2*(d+1:ℝ)^2*Q^2)) he]
      with N hconst
    intro j ω hω
    have hh := adjustedRawFactor_bound_on_sharpMinorGood hP hω hQ j.z j.im_ne_zero j.real_bound
      j.lower_height j.upper_height (hQz j.z j.real_bound (abs_pos.mpr j.im_ne_zero) j.upper_height)
      φ K hK hφ j.factor j.valid j.deleted_bound j.length_bound j.primitive
    apply hh.trans
    convert hconst j.factor.degree j.degree_bound
      (1/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt |j.z.im|)) (by positivity) using 1 <;>
      dsimp [a] <;> congr 2 <;> ring
  have hh := uniform_norm_moment_of_shifted_overwhelming_event F a G r hr (B:ℝ) C' (b:ℝ)
    hC' hrough hscale htail hgood hε
  filter_upwards [hh] with N hN j
  simpa only [F,a,←pow_mul,Nat.mul_comm j.factor.degree r] using hN j

end FluctuationWord
end PolynomialWigner
