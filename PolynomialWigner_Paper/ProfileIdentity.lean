import PolynomialWigner_Paper.ProfileSplit

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Q : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : Q.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)

theorem profileIdentity (b : BoundaryData (Fintype.card κ)) (E : ℝ) (w : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ = X i)
    (hn : 0 < N) (hz : (spectralParameter N E b.sigma w).im ≠ 0) :
    let x := eigen hp X hX
    let V := S.overlapEigenvectors hp X hX
    let z := spectralParameter N E b.sigma w
    xi b (Q.resolventMean z X) (scalar x E b w) -
      refDeviation b (Q.resolventMean (refPoint E N) X) =
      (N:ℂ)⁻¹ • ∑ i, (((x i:ℂ)-z)⁻¹-((x i:ℂ)-refPoint E N)⁻¹) • dev b V i i := by
  intro x V z
  let B := physicalBlockMeanLinearMap (N:ℂ)⁻¹ (S.schurBackground X)
  have he (t : ℂ) (ht : t.im ≠ 0) : Q.resolventMean t X =
      matrixSpectralTransform x (physicalSpectralWeight V) B t := S.mean_spectral hp X hX t ht
  have ht : (refPoint E N).im ≠ 0 := abs_pos.mp
    (by rw [(refNear E hn).2]; exact refPos hn)
  have h0 : Q.resolventMean (refPoint E N) X 0 0 = physicalStieltjes x (refPoint E N) := by
    have h := Q.distinguished_physical_trace p hp (S.realizes hp) X hX _ ht
    rw [trace_distinguished_mul] at h
    exact h
  simp_rw [devDiag]
  rw [refDeviation,h0,scalarEq x E b w hn,(densityReal b).2,he z hz,he _ ht]
  exact matrixSpectralRemainder_sub x (physicalSpectralWeight V) B b.U b.P _ _ z _

theorem xiZero {b : BoundaryData d} {p : NCPolynomial k} (hp : SelfAdjointPolynomial p)
    (hP : P.Realizes p) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ = X i)
    (hn : 0 < N) (hz : (spectralParameter N E b.sigma w).im ≠ 0) :
    xi b (P.resolventMean (spectralParameter N E b.sigma w) X)
      (scalar (eigen hp X hX) E b w) 0 0 = 0 := by
  rw [xi,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    scalarEntry hp hP X hX hn hz,(densityReal b).2,← (densityReal b).1,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sigmaPos b).ne'),sub_self]

def profileCost (b : BoundaryData d) (C M J L : ℝ) :=
  Real.sqrt (M*b.sigma) + Real.sqrt C + (J+‖b.P‖/b.sigma)*(32*C) + (1+‖b.P‖/b.sigma)*L

theorem profilePrice (b : BoundaryData d) {M J L x y : ℝ} (hn : 0 < N)
    (hc : 0 < C) (hm : 0 < M) (hj : 0 < J) (hl : 0 < L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (N:ℝ)⁻¹ * (Real.sqrt (M*b.sigma)*N*x*y + Real.sqrt C*N*tenth N*y +
      (J+‖b.P‖/b.sigma)*(32*C*N*tenth N)) + (1+‖b.P‖/b.sigma)*(L*tenth N) ≤
    profileCost b C M J L * (y*(1+x)+tenth N) := by
  have ht := tenthPos hn
  have ht' : tenth N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have hs := sigmaPos b
  have hN : 0 < (N:ℝ) := by positivity
  have ha : x*y ≤ y*(1+x)+tenth N := by linarith
  have hb : tenth N*y ≤ y*(1+x)+tenth N := by
    nlinarith [mul_le_of_le_one_left hy ht']
  have he : tenth N ≤ y*(1+x)+tenth N := le_add_of_nonneg_left (by positivity)
  unfold profileCost
  conv_rhs => rw [add_mul,add_mul,add_mul]
  apply le_trans _ (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left he (by positivity))) (mul_le_mul_of_nonneg_left he (by positivity)))
  apply le_of_eq
  field_simp
  ring

#print axioms profileIdentity
end PolynomialWigner.Paper45
