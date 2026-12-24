import PolynomialWigner_Paper.SpectralErrors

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

def wardCost (b : BoundaryData d) (M C : ℝ) :=
  M*b.sigma*scalarCost b (descentCost d M C)

theorem sumPos (hc : 1 ≤ C) (hm : 0 < M) (hx : 0 < ξ) : 0 ≤ sumCost (2*C+1) M ξ := by
  have := realPowerTailConstant_pos (by linarith : 1 < 1+ξ)
  have := zero_le_one.trans hc
  unfold sumCost
  positivity

omit [DecidableEq κ] in
theorem Micro.squareSum (a : Micro hp Q E b T ξ R C M L X hX)
    (hm : 0 < M) (hw : w ∈ T) :
    (∑ i, 1/‖(eigen hp X hX i:ℂ)-spectralParameter N E b.sigma w‖^2) ≤
      wardCost b M C * ((N:ℝ)^2 * (N:ℝ)^ξ) := by
  have := sigmaPos b
  apply (microWardBound _ _ _ _ a.pos (a.near w hw)).trans
  exact (mul_le_mul_of_nonneg_left (a.stieltjes w hw) (by positivity)).trans_eq (by unfold wardCost; ring)

def bgCost (P : Pencil k d) (b : BoundaryData d) (B C M ξ : ℝ) :=
  transCost P B * (1+sumCost (2*C+1) M ξ) + pairBgCost P B b.sigma * wardCost b M C

def Background (P : Pencil k d) (β : Beta) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (V : Lifted d N) (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (T : Set ℂ) (ξ A : ℝ) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, let z := spectralParameter N E b.sigma u
    let w := spectralParameter N E b.sigma v
    (β = .one → ‖transTerm P X z - spectralForm P V true (pole x z) (pole x z)‖ ≤
      A * (N:ℝ)^(ξ-1)) ∧
    ‖pairTerm P X b.sigma z w - spectralForm P V false (pole x z) (secondPole x w b.sigma)‖ ≤
      A * (N:ℝ)^(ξ-1)

theorem costNonneg {B : ℝ} (hb : 0 < B) (hs : 0 < r) :
    0 ≤ transCost P B ∧ 0 ≤ pairBgCost P B r := by
  unfold transCost partialTransposeBound pairBgCost internalTraceBound
  constructor <;> positivity

omit [DecidableEq κ] in
theorem Micro.background {V : Lifted (Fintype.card κ) N} {B : ℝ}
    (a : Micro hp Q E b T ξ R C M L X hX) (hc : 1 ≤ C) (hm : 0 < M) (hx : 0 < ξ)
    (hb : 0 < B) (h : SpectralErrors Q β X V (eigen hp X hX) b.sigma B) :
    Background Q β X V (eigen hp X hX) E b T ξ (bgCost Q b B C M ξ) := by
  intro u hu v hv z w
  have hn := a.pos
  have hs := sigmaPos b
  obtain ⟨ht,hp'⟩ := costNonneg (P:=Q) hb hs
  have hh := sumPos hc hm hx
  have hd : 0 ≤ wardCost b M C := mul_nonneg (mul_nonneg hm.le hs.le) (scalarCostPos b hm hc)
  have he := h z w (a.near u hu).off (a.near v hv).off
  unfold bgCost
  rw [add_mul]
  have hr : 0 < (N:ℝ) := by positivity
  have hy : (N:ℝ)^(ξ-1)=(N:ℝ)⁻¹*(N:ℝ)^ξ := by rw [Real.rpow_sub hr,Real.rpow_one,div_eq_inv_mul]
  constructor
  · intro hβ
    apply (he.1 hβ).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_assoc,hy]
    apply mul_le_mul_of_nonneg_left _ ht
    rw [add_mul,one_mul]
    apply add_le_add
    · exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast
        (show 1 ≤ N from hn)) hx.le)
    apply (mul_le_mul_of_nonneg_left (a.first u hu) (sq_nonneg _)).trans_eq
    rw [Real.rpow_add hr,Real.rpow_one]
    field_simp
    ring
  · apply he.2.trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc,hy]
    apply mul_le_mul_of_nonneg_left _ hp'
    apply (mul_le_mul_of_nonneg_left (a.squareSum hm hv) (by positivity)).trans_eq
    field_simp
    ring

#print axioms Micro.background
end PolynomialWigner.Paper45
