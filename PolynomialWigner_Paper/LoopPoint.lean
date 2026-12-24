import PolynomialWigner_Paper.LoopError

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)
set_option maxHeartbeats 1800000

variable {n : ℕ} (L : SpectralRealization W p)

def loopGap (P : Pencil k d) (hp : SelfAdjointPolynomial p) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (L : SpectralRealization W p) (N : ℕ)
    (w : ℂ) (v : Fin n → ℂ) (ω : Ω) :=
  sdAt P hp W E b N w v ω - mode P b * loopIntegrand β (scaledParticles L E b.sigma N ω) b.center w v

omit [IsProbabilityMeasure μ] [DecidableEq κ] in
theorem loopCanonical (ω : Ω) (w : ℂ) (v : Fin n → ℂ) :
    let x := eigen hp (fun i => W.X N i ω) (W.hermitian N · ω)
    loopIntegrand β (scaledParticles L E b.sigma N ω) b.center w v =
    loopIntegrand β (rescaledParticles x E b.sigma) b.center w v := by
  simp only [loopIntegrand,eigen,L.microscopicResolvent_canonical hp,L.resolventDerivative_canonical hp,
    L.interaction_canonical hp]

theorem lossNonneg {Y : ℝ} (hy : 0 ≤ Y) (N : ℕ) : 0 ≤ loopLoss N Y := by
  unfold loopLoss tenth
  positivity

def gapPrice (n : ℕ) (H K U : ℝ) := (2+n:ℝ)*(|H|+2*|K|)*2*U^n

omit [IsProbabilityMeasure μ] in
theorem loopPoint {T : Set ℂ} {R C M D H K ξ : ℝ} {ω : Ω}
    (hc : 1 ≤ C) (hm : 0 < M) (hx : 0 < ξ)
    (a : Micro hp P E b T ξ R C M D (fun i => W.X N i ω) (W.hermitian N · ω))
    (h : Reduced S hp W E b T ξ H N ω)
    (g : Corrected P β (fun i => W.X N i ω) (eigen hp (fun i => W.X N i ω) (W.hermitian N · ω)) E b T
      (K*corrRate N ξ (actualError S hp W E b.P N ω)))
    (w : ℂ) (hw : w ∈ T) (v : Fin n → ℂ) (hv : ∀ j, v j ∈ T) :
    let U := 1+scalarCost b (descentCost (Fintype.card κ) M C)
    ‖loopGap P hp W E b L N w v ω‖ ≤ gapPrice n H K U *
      (N:ℝ)^(((n:ℝ)+2)*ξ) * loopLoss N (actualError S hp W E b.P N ω) := by
  intro U
  let X := fun i => W.X N i ω
  let x := eigen hp X (W.hermitian N · ω)
  let y := rescaledParticles x E b.sigma
  let z := spectralParameter N E b.sigma w
  let Y := actualError S hp W E b.P N ω
  let A := (N:ℝ)^(2*ξ)*(2*loopLoss N Y)
  have hn := a.pos
  have hy : 0 ≤ Y := actualError_nonneg S hp W E b.P N ω
  have ha : 0 ≤ A := mul_nonneg (by positivity) (mul_nonneg (by norm_num) (lossNonneg hy _))
  obtain ⟨he,hf⟩ := boundBoth hn hy hx
  have hg : K*corrRate N ξ Y ≤ |K| * A := by
    have hh : 0 ≤ corrRate N ξ Y := by unfold corrRate; positivity
    exact mul_le_mul (le_abs_self _) hf hh (abs_nonneg _)
  have hq : ‖trace (quad P z (P.resolventMean z X)) - mode P b *
      (microscopicResolvent y b.center w^2+1)‖ ≤ |H| * A := by
    apply (h w hw).trans
    rw [mul_assoc]
    have := tenthPos hn
    exact mul_le_mul (le_abs_self _) he (by positivity) (abs_nonneg _)
  have ht := scalarCostPos b hm hc
  have hu : 1 ≤ U*(N:ℝ)^ξ := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right ht) (Real.one_le_rpow (by exact_mod_cast hn) hx.le)
  have hs (j) : ‖microscopicResolvent y b.center (v j)‖ ≤ U*(N:ℝ)^ξ :=
    (a.stieltjes _ (hv j)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (by positivity))
  rw [loopGap,loopCanonical hp W E L]
  apply (scalarError β y b.center w v (mode P b) _ (transTerm P X z)
    (fun j => pairTerm P X b.sigma z (spectralParameter N E b.sigma (v j)))
    (by positivity : 0 ≤ |H| * A) (by positivity : 0 ≤ |K| * A) hu hq
    (fun hβ => ((g w hw w hw).1 hβ).trans hg) (fun j => (g w hw _ (hv j)).2.trans hg) hs).trans_eq
  have hr' : 0 < (N:ℝ) := by positivity
  rw [add_mul (n:ℝ),Real.rpow_add hr',mul_comm (n:ℝ),Real.rpow_mul_natCast hr'.le,mul_pow]
  unfold gapPrice A Y
  ring

#print axioms loopPoint
end PolynomialWigner.Paper45
