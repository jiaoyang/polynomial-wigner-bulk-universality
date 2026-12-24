import PolynomialWigner.VariableLowerCoefficientScales
import PolynomialWigner.ActualCutBudgetGrowth

/-! From original resolvent events to the high-moment bootstrap at every loss. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Numerical scaling of a genuine original-event packet. The bounds here
refer to deterministic matrices and undifferentiated one-resolvent losses,
not to derivative channels or moments. -/
structure VariableScaledMomentEvent {k d n : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (W : WignerInput k β Ω μ) (P : Pencil k d)
    (T : ℕ → Fin n → TwoResolventTraceData d) (m : ℕ) (δ C₀ : ℝ) where
  event : VariableActualMomentEvent W P T m 1
  Pbound : ℝ
  Bbound : ℝ
  Mbound : ℝ
  B₀ : ℝ
  B₁ : ℝ
  Ch : ℝ
  CE : ℝ
  nonneg : 0 ≤ Pbound ∧ 0 ≤ Bbound ∧ 0 ≤ Mbound ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ Ch ∧ 0 ≤ CE
  functional_norm : ∀ N i, ‖event.functionalMap N i‖ ≤ Pbound
  Ba_norm : ∀ N i, ‖(T N i).Ba‖ ≤ Bbound
  Mt_norm : ∀ N i, ‖event.Mt N i‖ ≤ Mbound
  leading_constant : (1+CE)*event.leadingConstant Pbound ≤ C₀
  scale : ∀ᶠ N : ℕ in atTop,
    (N : ℝ)^(-(2/3 : ℝ)) ≤ event.η N ∧ event.η N ≤ 1/(4*(C₀+1)) ∧
    event.ε N ≤ CE*(event.η N+(N : ℝ)^δ/((N : ℝ)*event.η N)) ∧
    event.B N ≤ B₀+B₁*(N : ℝ)^δ/((N : ℝ)*(event.η N)^2) ∧
    nonlinearCutConstant m n event.truncation (event.Ccut N) ≤ Ch*(N : ℝ)^δ ∧
    event.CGs N≤(N:ℝ)^δ ∧ event.CY N≤(N:ℝ)^δ ∧ event.CT N≤(N:ℝ)^δ

namespace VariableScaledMomentEvent
variable {k d n m : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable {W : WignerInput k β Ω μ} {P : Pencil k d} {T : ℕ → Fin n → TwoResolventTraceData d}
variable {δ C₀ : ℝ} (H : VariableScaledMomentEvent W P T m δ C₀)

/-- The actual moment inequality with every coefficient converted to a
single arbitrarily small power of N. No moment estimate is assumed. -/
theorem high_moment_inequality (p : NCPolynomial k) (hP : P.Realizes p)
    (hδ : 0 < δ) (hδsmall : δ < 1/3) (hC₀ : 0 ≤ C₀) (ε : ℝ) (hloss : 2*δ ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
      (∫ ω, H.event.energy N ω^(2*m+2) ∂μ) ≤
      (∫ ω, H.event.energy N ω^(2*m+2) ∂μ)/2+
      (C*(N : ℝ)^ε)*(∫ ω, H.event.energy N ω^(2*m+1) ∂μ)+
      (C*(N : ℝ)^ε)*(∫ ω, H.event.energy N ω^((2*m+1 : ℕ)+(1/2 : ℝ)) ∂μ)+1 := by
  rcases H.nonneg with ⟨hP₀,hB,hM,hB₀,hB₁,hCh,hCE⟩
  obtain ⟨C,hC,hcoeff⟩ := H.event.exists_lower_coefficient_scales H.Pbound H.Bbound H.Mbound H.B₀ H.B₁ H.Ch H.CE
    hP₀ hB hM hB₀ hB₁ hCh hCE H.functional_norm H.Ba_norm H.Mt_norm
  refine ⟨2*C,by positivity,?_⟩
  have htop := eventually_mesoscopic_top_coefficient_le_half (ε := δ) hC₀ hδsmall
  have herr := VariableActualMomentEvent.error_eventually_le_one (n := n) (R := 1) (by norm_num)
  filter_upwards [H.event.integrated_moment_inequality p hP,H.scale,htop,herr,eventually_ge_atTop 1]
    with N hm hs ht he hN
  rcases hs with ⟨hs₁,hs₂,hs₃,hs₄,hs₅,hs₆,hs₇,hs₈⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hη := H.event.eta_pos N
  have hNη : 1 ≤ (N : ℝ)*H.event.η N := by
    calc
      _ ≤ (N : ℝ)^(1/3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      _ = (N : ℝ)*(N : ℝ)^(-(2/3 : ℝ)) := by
        conv_rhs => lhs; rw [←Real.rpow_one (N : ℝ)]
        rw [←Real.rpow_add hNr]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hs₁ hNr.le
  have hδN : 1 ≤ (N : ℝ)^δ := Real.one_le_rpow hN1 hδ.le
  obtain ⟨hlower,hhalf⟩ := hcoeff N hNpos ((N : ℝ)^δ) hδN hNη hs₃ hs₄ hs₅ hs₆ hs₇ hs₈
  obtain ⟨hden,hdenhalf⟩ := mesoscopic_inverse_coefficients hNr hs₁
  have hpow : ((N : ℝ)^δ)^2 ≤ (N : ℝ)^ε := by
    rw [←Real.rpow_mul_natCast hNr.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num
    linarith
  have hlower' : H.event.totalLower N ≤ (2*C)*(N : ℝ)^ε := by
    apply hlower.trans
    calc
      _ ≤ C*(((N : ℝ)^δ)^2)*2 := by gcongr; linarith
      _ ≤ C*((N : ℝ)^ε)*2 := by gcongr
      _ = _ := by ring
  have hdenhalf' : 1/((N : ℝ)*H.event.η N*Real.sqrt (H.event.η N)) ≤ 1 := by
    have hp : (H.event.η N)^(3/2 : ℝ) = H.event.η N*Real.sqrt (H.event.η N) := by
      rw [show (3/2 : ℝ)=1+1/2 by norm_num,Real.rpow_add hη,Real.rpow_one,←Real.sqrt_eq_rpow]
    simpa only [hp,mul_assoc] using hdenhalf
  have hhalf' : H.event.totalHalf N ≤ (2*C)*(N : ℝ)^ε := by
    apply hhalf.trans
    calc
      _ = (C*((N : ℝ)^δ)^2)*(1/((N : ℝ)*H.event.η N*Real.sqrt (H.event.η N))) := by ring
      _ ≤ C*((N : ℝ)^δ)^2 := mul_le_of_le_one_right (by positivity) hdenhalf'
      _ ≤ C*(N : ℝ)^ε := mul_le_mul_of_nonneg_left hpow hC
      _ ≤ _ := by nlinarith [Real.rpow_nonneg hNr.le ε]
  have htop' : H.event.totalLeading N ≤ 1/2 := by
    have hlead := H.event.leadingConstant_nonneg H.Pbound hP₀
    have hdiv : 0 ≤ (N : ℝ)^δ/((N : ℝ)*H.event.η N) := by positivity
    have hε : H.event.η N+H.event.ε N ≤
        (1+H.CE)*(H.event.η N+(N : ℝ)^δ/((N : ℝ)*H.event.η N)) := by
      nlinarith only [hs₃,hdiv]
    apply (H.event.totalLeading_scale N H.Pbound hP₀ (H.functional_norm N)).trans
    calc
      _ ≤ H.event.leadingConstant H.Pbound*
          ((1+H.CE)*(H.event.η N+(N : ℝ)^δ/((N : ℝ)*H.event.η N))) :=
        mul_le_mul_of_nonneg_left hε hlead
      _ = ((1+H.CE)*H.event.leadingConstant H.Pbound)*
          (H.event.η N+(N : ℝ)^δ/((N : ℝ)*H.event.η N)) := by ring
      _ ≤ C₀*(H.event.η N+(N : ℝ)^δ/((N : ℝ)*H.event.η N)) :=
        mul_le_mul_of_nonneg_right H.leading_constant (by positivity)
      _ ≤ 1/2 := ht (H.event.η N) hs₁ hs₂
  have hI (q : ℝ) : 0 ≤ ∫ ω, (H.event.energy N ω)^q ∂μ :=
    integral_nonneg (fun ω => Real.rpow_nonneg (zero_le_one.trans (one_le_regularTraceSize _)) _)
  have hI₀ : 0 ≤ ∫ ω, H.event.energy N ω^(2*m+2) ∂μ := by
    simpa only [Real.rpow_natCast] using hI (2*m+2 : ℕ)
  have hI₁ : 0 ≤ ∫ ω, H.event.energy N ω^(2*m+1) ∂μ := by
    simpa only [Real.rpow_natCast] using hI (2*m+1 : ℕ)
  have hI₂ := hI ((2*m+1 : ℕ)+(1/2 : ℝ))
  have hb := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right htop' hI₀) (mul_le_mul_of_nonneg_right hlower' hI₁))
    (mul_le_mul_of_nonneg_right hhalf' hI₂)) he
  exact hm.trans (hb.trans_eq (by ring))

end VariableScaledMomentEvent
end PolynomialWigner
