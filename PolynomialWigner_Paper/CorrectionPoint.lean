import PolynomialWigner_Paper.PoleControl
import PolynomialWigner.ContractionNormalization

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {J L M R ξ : ℝ} {T : Set ℂ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : Q.PolynomialSchurRealization p) {hp : SelfAdjointPolynomial p}
    {X : Fin k → Matrix (Fin N) (Fin N) ℂ} {hX : ∀ i, (X i)ᴴ = X i}
    {b : BoundaryData (Fintype.card κ)}

theorem mainTerms (P : Pencil k d) (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d)
    (u v : ℂ) (hn : 0 < N) :
    let z := spectralParameter N E b.sigma u
    let w := spectralParameter N E b.sigma v
    let y := rescaledParticles x E b.sigma
    targetTrace P b*(∑ i, pole x z i*pole x z i) = mode P b*resolventDerivative y u ∧
    targetTrace P b*(∑ i, pole x z i*secondPole x w b.sigma i) = mode P b*interaction y u v := by
  intro z w y
  simp only [targetTrace,secondPole,pole,invGap,resolventDerivative,interaction,y,
    rescaled_reciprocal _ _ _ hn.ne' (sigmaPos b).ne',Finset.mul_sum,mul_inv,div_eq_mul_inv,
    inv_pow,z,w]
  constructor <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

def Corrected (P : Pencil k d) (β : Beta) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (T : Set ℂ) (A : ℝ) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, let z := spectralParameter N E b.sigma u
    let w := spectralParameter N E b.sigma v
    let y := rescaledParticles x E b.sigma
    (β = .one → ‖transTerm P X z - mode P b*resolventDerivative y u‖ ≤ A) ∧
    ‖pairTerm P X b.sigma z w - mode P b*interaction y u v‖ ≤ A

theorem mergeBackground {A B Y : ℝ} {u v t : ℂ}
    (hn : 0 < N) (hy : 0 ≤ Y) (ha : 0 ≤ A)
    (h1 : ‖u-v‖ ≤ A*(N:ℝ)^(ξ-1)) (h2 : ‖v-t‖ ≤ B*corrRate N ξ Y) :
    ‖u-t‖ ≤ (A+B)*corrRate N ξ Y := by
  rw [add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub u v t).trans
  apply add_le_add _ h2
  apply h1.trans
  apply mul_le_mul_of_nonneg_left _ ha
  unfold corrRate
  apply le_add_of_nonneg_of_le (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

def correctionPrice (P : Pencil k d) (b : BoundaryData d) (B C M J ξ : ℝ) :=
  bgCost P b B C M ξ + formPrice P b J (poleCost b M C ξ)

omit [DecidableEq κ] in
theorem Micro.correction {V : Lifted (Fintype.card κ) N} {B : ℝ}
    (a : Micro hp Q E b T ξ R C M L X hX) (hc : 1 ≤ C) (hm : 0 < M)
    (hx : 0 < ξ) (hx' : ξ < 1/10) (hh : refHeight N ≤ etaStar N/2)
    (hb : 0 < B) (hj : 0 < J) (hv : GlobalBounds V J)
    (h : Background Q β X V (eigen hp X hX) E b T ξ (bgCost Q b B C M ξ)) :
    let x := eigen hp X hX
    Corrected Q β X x E b T (correctionPrice Q b B C M J ξ*corrRate N ξ (win x E b V)) := by
  intro x u hu v hv' z w y
  have hpk := poleCostPos b hm hc hx
  have ha : 0 ≤ bgCost Q b B C M ξ := by
    obtain ⟨h1,h2⟩ := costNonneg (P:=Q) hb (sigmaPos b)
    have := sumPos hc hm hx
    have hd : 0 ≤ wardCost b M C := mul_nonneg (mul_nonneg hm.le (sigmaPos b).le) (scalarCostPos b hm hc)
    unfold bgCost
    positivity
  obtain ⟨hf,_,hs⟩ := a.poles hc hm hx hx' hh hu
  have hg := (a.poles hc hm hx hx' hh hv').2.1
  obtain ⟨ht,hi⟩ := mainTerms Q x E b u v a.pos
  obtain ⟨h1,h2⟩ := h u hu v hv'
  rw [← ht,← hi]
  exact ⟨fun hβ => mergeBackground a.pos (winNonneg _ _ _ _) ha (h1 hβ)
    (formEstimate Q b true hf hf hv hj hpk a.pos hs),
    mergeBackground a.pos (winNonneg _ _ _ _) ha h2 (formEstimate Q b false hf hg hv hj hpk a.pos hs)⟩

#print axioms Micro.correction
end PolynomialWigner.Paper45
