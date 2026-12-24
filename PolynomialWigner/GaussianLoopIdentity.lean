import PolynomialWigner.UniformResolventMoments
import PolynomialWigner.LoopEquations

/-! The exact finite Gaussian confinement term and its lower-order moment bound. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace PolynomialWigner

def gaussianConfinement {N n : ℕ} (x : Fin N → ℝ) (center : ℝ) (w : ℂ)
    (aux : Fin n → ℂ) : ℂ :=
  (w/(N:ℂ))*microscopicResolvent x center w * ∏ a, microscopicResolvent x center (aux a)

def gaussianLoopIntegrand {N n : ℕ} (β : Beta) (x : Fin N → ℝ) (center : ℝ)
    (w : ℂ) (aux : Fin n → ℂ) : ℂ :=
  loopIntegrand β x center w aux + gaussianConfinement x center w aux

def GaussianFiniteLoopIdentity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (β : Beta) (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ) : Prop :=
  ∀ N, 0<N → ∀ n, ∀ w : ℂ, w.im≠0 → ∀ aux : Fin n → ℂ,
    (∀ a, (aux a).im≠0) → (∫ ω, gaussianLoopIntegrand β (x N ω) center w aux ∂μ)=0

theorem integrable_resolvent_with_aux {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N n : ℕ} {x : Ω → Fin N → ℝ}
    (hx : ∀ i, Measurable (fun ω => x ω i)) (center : ℝ) {w : ℂ} (hw : w.im≠0)
    (aux : Fin n → ℂ) (ha : ∀ a, (aux a).im≠0) :
    Integrable (fun ω => microscopicResolvent (x ω) center w *
      ∏ a, microscopicResolvent (x ω) center (aux a)) μ := by
  simpa only [pow_one, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using
    integrable_microscopicResolvent_product hx center (Fin.cons w aux)
      (Fin.cases hw ha) (fun _ => 1)

theorem integrable_gaussianConfinement {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N n : ℕ} {x : Ω → Fin N → ℝ}
    (hx : ∀ i, Measurable (fun ω => x ω i)) (center : ℝ) {w : ℂ} (hw : w.im≠0)
    (aux : Fin n → ℂ) (ha : ∀ a, (aux a).im≠0) :
    Integrable (fun ω => gaussianConfinement (x ω) center w aux) μ := by
  simpa only [gaussianConfinement, mul_assoc] using
    (integrable_resolvent_with_aux hx center hw aux ha).const_mul (w/(N:ℂ))

theorem integrable_gaussianLoopIntegrand {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N n : ℕ} {x : Ω → Fin N → ℝ}
    (hx : ∀ i, Measurable (fun ω => x ω i)) (β : Beta) (center : ℝ)
    {w : ℂ} (hw : w.im≠0) (aux : Fin n → ℂ) (ha : ∀ a, (aux a).im≠0) :
    Integrable (fun ω => gaussianLoopIntegrand β (x ω) center w aux) μ :=
  (integrable_loopIntegrand hx β center hw aux ha).add
    (integrable_gaussianConfinement hx center hw aux ha)

theorem norm_gaussianConfinement_balanced {N : ℕ} (hN : 0<N) (x : Fin N → ℝ)
    (center : ℝ) (q : ℕ) (w : ℂ) :
    ‖gaussianConfinement x center w (momentAux q w)‖ ≤
      ‖w‖ * ‖microscopicResolvent x center w‖^(2*q+3) := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hdiv : ‖w‖/(N:ℝ)≤‖w‖ := div_le_self (norm_nonneg _) hn
  simp only [gaussianConfinement, norm_mul, norm_div, Complex.norm_natCast,
    norm_momentAux_product]
  calc
    _ ≤ ‖w‖ * ‖microscopicResolvent x center w‖ *
        ‖microscopicResolvent x center w‖^(2*q+2) := by
      gcongr
    _ = _ := by rw [show 2*q+3=(2*q+2)+1 by omega, pow_succ]; ring

theorem norm_gaussianLoop_remainder_upper {N : ℕ} (hN : 0<N) (β : Beta)
    (x : Fin N → ℝ) (center : ℝ) (q : ℕ) {w : ℂ} (hw : 0<w.im) :
    ‖gaussianLoopIntegrand β x center w (momentAux q w) -
      ((‖microscopicResolvent x center w‖^(2*q+4):ℝ):ℂ)‖ ≤
      (1/w.im+1+2*(q+(q+2):ℕ)/w.im^2+‖w‖) *
        (1+‖microscopicResolvent x center w‖^(2*q+3)) := by
  let D : ℝ := 1/w.im+1+2*(q+(q+2):ℕ)/w.im^2
  let t : ℝ := ‖microscopicResolvent x center w‖^(2*q+3)
  have he : gaussianLoopIntegrand β x center w (momentAux q w) -
      ((‖microscopicResolvent x center w‖^(2*q+4):ℝ):ℂ) =
      (loopIntegrand β x center w (momentAux q w) -
        ((‖microscopicResolvent x center w‖^(2*q+4):ℝ):ℂ)) +
      gaussianConfinement x center w (momentAux q w) := by
    unfold gaussianLoopIntegrand; ring
  rw [he]
  calc
    _ ≤ ‖loopIntegrand β x center w (momentAux q w) -
        ((‖microscopicResolvent x center w‖^(2*q+4):ℝ):ℂ)‖ +
        ‖gaussianConfinement x center w (momentAux q w)‖ := norm_add_le _ _
    _ ≤ D*(1+t)+‖w‖*t := add_le_add
      (norm_loopIntegrand_remainder_upper β x center q hw)
      (norm_gaussianConfinement_balanced hN x center q w)
    _ ≤ (D+‖w‖)*(1+t) := by nlinarith [norm_nonneg w]
    _ = _ := rfl

end PolynomialWigner
