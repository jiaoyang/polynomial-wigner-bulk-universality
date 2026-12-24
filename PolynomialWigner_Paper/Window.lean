import PolynomialWigner.PolynomialSchurFock
import PolynomialWigner.PolynomialSchurSpectral

/- A new deterministic part of Lemma 5.1 and Proposition 5.2.
   Sum over every ordered pair in the window before estimating the trace. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner.Paper45
variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
set_option maxHeartbeats 1200000

def etaStar (N : ℕ) : ℝ := (N : ℝ) ^ (-(3:ℝ)/5)

/-- x contains the centered, unscaled eigenvalues. V contains the lifted columns.
The order of the two summation indices is chosen to match physicalOverlap_trace.
The diagonal test uses label equality even at a repeated eigenvalue. -/
def windowError (x : Fin N → ℝ) (η : ℝ) (V : Matrix (α × Fin N) (Fin N) ℂ)
    (Q : Matrix α α ℂ) (o : α) : ℝ :=
  ∑ ij : Fin N × Fin N, if |x ij.1| ≤ η ∧ |x ij.2| ≤ η then
    overlapHSSq (physicalOverlap V ij.2 ij.1 -
      ((if ij.2 = ij.1 then 1 else 0 : ℂ) / Q o o) • Q) else 0

def testMass (x : Fin N → ℝ) (η : ℝ) (V : Matrix (α × Fin N) (Fin N) ℂ)
    (B : Matrix α α ℂ) : ℝ :=
  ∑ ij : Fin N × Fin N, if |x ij.1| ≤ η ∧ |x ij.2| ≤ η then
    ‖(V.conjTranspose * Matrix.kronecker B (1 : Matrix (Fin N) (Fin N) ℂ) * V)
      ij.1 ij.2‖ ^ 2 else 0

/-- Coordinate identity of Lemma 5.1, summed over all labels. -/
theorem windowError_eq_sum (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (Q : Matrix α α ℂ) (o : α)
    (hV : ∀ i j, physicalOverlap V i j o o = if i = j then 1 else 0) :
    windowError x η V Q o = ∑ a, ∑ b, testMass x η V (regularCoordinate Q o a b) := by
  classical
  unfold windowError testMass
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset (Fin N × Fin N)))]
  apply Finset.sum_congr rfl
  intro ij _
  by_cases h : |x ij.1| ≤ η ∧ |x ij.2| ≤ η
  · simp only [if_pos h, overlapHSSq]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [← physicalOverlap_trace, regularCoordinate_pairing, hV]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    congr 3
    ring
  · simp [h]

theorem onePair (x y : ℝ) (a : ℂ) {n η : ℝ} (hn : 0 < n) (hη : 0 < η) :
    (if |x| ≤ η ∧ |y| ≤ η then ‖a‖^2 else 0) ≤
      4*n*η^2 * overlapSummand n η x y a := by
  split
  next h =>
    have hx : x^2 + η^2 ≤ 2*η^2 := by nlinarith [sq_abs x, h.1, abs_nonneg x]
    have hy : y^2 + η^2 ≤ 2*η^2 := by nlinarith [sq_abs y, h.2, abs_nonneg y]
    unfold overlapSummand
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖a‖^2 * (n * (2*η^2) * (2*η^2)) := by gcongr
      _ = _ := by ring
  next => exact mul_nonneg (by positivity) (overlapSummand_nonneg hn hη x y a)

omit [DecidableEq α] in
/-- The factor 4Nη² is paid once for the entire window. -/
theorem testMass_le (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (B : Matrix α α ℂ)
    (hN : 0 < N) (hη : 0 < η) :
    testMass x η V B ≤ 4 * (N : ℝ) * η^2 * overlapPositiveTrace x η V B := by
  unfold testMass overlapPositiveTrace overlapPoissonMatrix
  dsimp only
  rw [poisson_spectral_trace, Finset.mul_sum]
  exact Finset.sum_le_sum fun ij _ => onePair _ _ _ (by exact_mod_cast hN) hη

theorem scale (N : ℕ) (hN : 0 < N) :
    (N:ℝ) * (etaStar N)^2 = (N:ℝ)^(-(1:ℝ)/5) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold etaStar
  rw [← Real.rpow_mul_natCast hn.le]
  calc
    _ = (N:ℝ)^(1+(-(3:ℝ)/5)*2) := by rw [Real.rpow_add hn, Real.rpow_one]; norm_num
    _ = _ := by norm_num

/-- The deterministic inequality needed before taking expectations in 5.2.
There are no absolute values on the right. -/
theorem windowError_le (x : Fin N → ℝ) (V : Matrix (α × Fin N) (Fin N) ℂ)
    (Q : Matrix α α ℂ) (o : α) (hN : 0 < N)
    (hV : ∀ i j, physicalOverlap V i j o o = if i = j then 1 else 0) :
    windowError x (etaStar N) V Q o ≤ 4 * (N:ℝ)^(-(1:ℝ)/5) *
      ∑ a, ∑ b, overlapPositiveTrace x (etaStar N) V (regularCoordinate Q o a b) := by
  rw [windowError_eq_sum x _ V Q o hV, ← scale N hN, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  exact Finset.sum_le_sum fun b _ => testMass_le _ _ _ _ hN (Real.rpow_pos_of_pos hn _)


section Actual
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
  {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
  (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
  (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose = X r)

/-- The window sum for the actual eigenvectors and the actual pencil inverse.
No condition of simple spectrum and no estimate on a maximum. -/
theorem actualWindowError_le (z : ℂ) (Q : InternalMatrix (Fintype.card κ)) (hN : 0 < N)
    (hη : z.im = etaStar N) :
    windowError
      (fun i => (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i - z.re)
      (etaStar N) (S.overlapEigenvectors hp X hX) Q 0 ≤
    4 * (N:ℝ)^(-(1:ℝ)/5) * ∑ a, ∑ b,
      let G := (P.evaluate z X)⁻¹
      let B := Matrix.kronecker (regularCoordinate Q 0 a b) (1 : Matrix (Fin N) (Fin N) ℂ)
      (Matrix.trace (hermitianImag G * B * hermitianImag G * B.conjTranspose)).re / (N:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hz : z.im ≠ 0 := hη.symm ▸ ne_of_gt (show 0 < etaStar N from Real.rpow_pos_of_pos hn _)
  have hv : ∀ i j, physicalOverlap (S.overlapEigenvectors hp X hX) i j 0 0 =
      if i=j then 1 else 0 :=
    S.schurLift_overlap_first_block X _ (unitary.coe_star_mul_self
      (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary)
  have h := windowError_le
    (fun i => (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues i - z.re)
    (S.overlapEigenvectors hp X hX) Q 0 hN hv
  have eqn (T : InternalMatrix (Fintype.card κ)) := S.overlapPositiveTrace hp X hX z hz T
  simp only [hη] at eqn
  simp_rw [eqn] at h
  exact h

end Actual

open MeasureTheory
/-- Use cancellation of each mean, keeping the signs inside the integral until
linearity has been applied. Traces in this identity are unnormalized. -/
theorem expected_four_signs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} [Fintype ι] (G : Ω → Matrix ι ι ℂ) (B : Matrix ι ι ℂ)
    (h : ∀ st, Integrable (fun ω => signedTwoTrace (G ω) B st) μ) :
    (∫ ω, Matrix.trace (hermitianImag (G ω) * B * hermitianImag (G ω) * B.conjTranspose) ∂μ) =
      (1 / 4 : ℂ) * ((∫ ω, signedTwoTrace (G ω) B (true,false) ∂μ) +
        (∫ ω, signedTwoTrace (G ω) B (false,true) ∂μ) -
        (∫ ω, signedTwoTrace (G ω) B (true,true) ∂μ) -
        (∫ ω, signedTwoTrace (G ω) B (false,false) ∂μ)) := by
  let f := fun st ω => signedTwoTrace (G ω) B st
  have hid (ω) : Matrix.trace (hermitianImag (G ω) * B * hermitianImag (G ω) * B.conjTranspose) =
      (1/4 : ℂ) * (f (true,false) ω + f (false,true) ω - f (true,true) ω - f (false,false) ω) :=
    imaginary_four_sign_trace _ _ _ _ rfl
  simp_rw [hid]
  have hsum : Integrable (fun ω => f (true,false) ω + f (false,true) ω) μ :=
    (h (true,false)).add (h (false,true))
  have hdif : Integrable (fun ω => f (true,false) ω + f (false,true) ω - f (true,true) ω) μ :=
    hsum.sub (h (true,true))
  have hf (st) : Integrable (f st) μ := h st
  rw [integral_const_mul, integral_sub hdif (hf (false,false)),
    integral_sub hsum (hf (true,true)), integral_add (hf (true,false)) (hf (false,true))]

/-- Conditional integration step for Proposition 5.2. Supply genuine means of
the normalized positive traces and measurability of the whole error.
The index γ is the set of internal coordinate pairs. -/
theorem integrate_window {Ω γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype γ] (D : Ω → ℝ) (f : γ → Ω → ℝ) (B : ℝ)
    (hd : Integrable D μ) (hf : ∀ a, Integrable (f a) μ)
    (hD : ∀ ω, D ω ≤ 4 * (N:ℝ)^(-(1:ℝ)/5) * ∑ a, f a ω)
    (hb : ∀ a, (∫ ω, f a ω ∂μ) ≤ B) :
    (∫ ω, D ω ∂μ) ≤ 4 * (N:ℝ)^(-(1:ℝ)/5) * (Fintype.card γ * B) := by
  let c := 4 * (N:ℝ)^(-(1:ℝ)/5)
  have hs : Integrable (fun ω => ∑ a, f a ω) μ :=
    integrable_finset_sum _ (fun a _ => hf a)
  refine (integral_mono hd (hs.const_mul c) hD).trans ?_
  rw [integral_const_mul, integral_finset_sum _ (fun a _ => hf a)]
  apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun a _ => hb a))

#print axioms integrate_window

#print axioms actualWindowError_le
#print axioms expected_four_signs

#print axioms windowError_eq_sum
#print axioms windowError_le

section Observable
open scoped ComplexOrder
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : Beta}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ)

/-- The actual error at a random input. Measurability of this definition
is a proof obligation even though the pointwise identities hold. -/
def actualError (Q : InternalMatrix (Fintype.card κ)) (N : ℕ) (ω : Ω) : ℝ :=
  let X := fun r => W.X N r ω
  let hX := fun r => W.hermitian N r ω
  let H : (evalMatrix p X).IsHermitian := hp N X hX
  windowError (fun i => H.eigenvalues i - E) (etaStar N) (S.overlapEigenvectors hp X hX) Q 0

/-- Open target for Proposition 5.2 on the given probability space.
The bound is for every positive size. Absorb finite initial sizes after
proving integrability, if the analytic bound is only eventual. -/
def WeakQUETarget : Prop :=
  IsProbabilityMeasure μ → Nonconstant p → (β = .one → RealCoefficients p) →
  ∀ b, RegularAt (S.fockSchurRealization hp).dysonData E b → b.P.PosDef →
    (∀ N, Integrable (actualError S hp W E b.P N) μ) ∧
    ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      (∫ ω, actualError S hp W E b.P N ω ∂μ) ≤ C * (N:ℝ)^(-(1:ℝ)/5 + ξ)

#check WeakQUETarget
end Observable

end PolynomialWigner.Paper45
