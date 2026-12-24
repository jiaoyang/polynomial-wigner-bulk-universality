import PolynomialWigner_Paper.ProfileIdentity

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

omit [DecidableEq κ] in
theorem Micro.starCounts (a : Micro hp Q E b T ξ R C M L X hX) (hx : ξ < 1/10)
    (hh : refHeight N ≤ etaStar N/2) : Counts (eigen hp X hX) E (etaStar N) (2*C+1) :=
  fun _ ht => a.counts _ ((floorRef a.pos hx).trans ((hh.trans (by linarith [starPos a.pos])).trans ht))

omit [DecidableEq κ] in
theorem Micro.displacement (a : Micro hp Q E b T ξ R C M L X hX) (hx : ξ < 1/10)
    (hw : w ∈ T) : ‖spectralParameter N E b.sigma w-(E:ℂ)‖ ≤ refHeight N :=
  (a.near w hw).close.trans (by linarith [floorRef a.pos hx,refPos a.pos])

theorem Micro.pointProfile (a : Micro hp Q E b T ξ R C M L X hX) (hx : ξ < 1/10)
    (hh : refHeight N ≤ etaStar N/2) (hc : 1 ≤ C) (hm : 0 < M) (hl : 0 < L)
    (hj : 0 < J) (hg : GlobalBounds (S.overlapEigenvectors hp X hX) J) (hw : w ∈ T) :
    let x := eigen hp X hX
    let V := S.overlapEigenvectors hp X hX
    let z := spectralParameter N E b.sigma w
    let s := scalar x E b w
    ‖xi b (Q.resolventMean z X) s‖ ≤ profileCost b (2*C+1) M J L *
      (Real.sqrt (win x E b V)*(1+Real.sqrt ‖s‖)+tenth N) := by
  intro x V z s
  have hn := a.pos
  have ha := a.near w hw
  have hs := sigmaPos b
  have hc' : 0 < 2*C+1 := by linarith
  have cnt := a.starCounts hx hh
  have h₁ := diagAtMicro x E b V hn hm ha
  have h₂ := diagAtRef x E b V hn hc' cnt
  have h₃ := farProfile hn hc' cnt hh (a.displacement hx hw)
  have h₄ := (diagSplit x E b V z (refPoint E N) hg).trans
    (add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left h₃ (by positivity)))
  have h₅ := (centeredReference b _).trans
    (mul_le_mul_of_nonneg_left a.reference (by positivity))
  have he := norm_add_le
    (xi b (Q.resolventMean z X) s - refDeviation b (Q.resolventMean (refPoint E N) X))
    (refDeviation b (Q.resolventMean (refPoint E N) X))
  rw [sub_add_cancel] at he
  apply he.trans
  have hi := profileIdentity S hp b E w X hX hn ha.off
  dsimp only at hi
  unfold z s x
  rw [hi,norm_smul,norm_inv,Complex.norm_natCast]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity)) h₅).trans
    (profilePrice b hn hc' hm hj hl (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem profileWeaken {L H y : ℝ} {s : ℂ} (hl : 0 ≤ L) (hH : 0 ≤ H)
    (hy : 0 ≤ y) (hn : 0 < N) (hx : 0 < ξ) (hs : ‖s‖ ≤ H*(N:ℝ)^ξ) :
    L*(y*(1+Real.sqrt ‖s‖)+tenth N) ≤
      L*(1+Real.sqrt H)*((N:ℝ)^(ξ/2)*y+tenth N) := by
  have ht := tenthPos hn
  have hu : 1 ≤ (N:ℝ)^(ξ/2) := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul hH,Real.sqrt_eq_rpow ((N:ℝ)^ξ),← Real.rpow_mul (Nat.cast_nonneg N),
    ← div_eq_mul_one_div] at hh
  rw [mul_assoc L]
  apply mul_le_mul_of_nonneg_left _ hl
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hu hh) hy,
    mul_nonneg (Real.sqrt_nonneg H) ht.le]

#print axioms Micro.pointProfile
end PolynomialWigner.Paper45
