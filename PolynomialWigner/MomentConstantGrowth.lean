import PolynomialWigner.ActualMomentMajorant

/-! Uniform rough growth of the numerical derivative budgets. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace SupportedResolventWord

/-- Number of single-resolvent factors in a monomial of the supported word. -/
def singleDegree : SupportedResolventWord → ℕ
  | .zero => 0
  | .single _ => 1
  | .regular => 0
  | .add e f => max (singleDegree e) (singleDegree f)
  | .join _ e f => singleDegree e + singleDegree f

/-- The derivative constant is a finite polynomial in the one-resolvent bound. -/
theorem boundConstant_le_singleDegree (M D : ℝ) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (e : SupportedResolventWord) :
    boundConstant M D e ≤ boundConstant 1 D e * M^singleDegree e := by
  induction e with
  | zero => simp [boundConstant,singleDegree]
  | single b => simp [boundConstant,singleDegree]
  | regular => simp [boundConstant,singleDegree]
  | add e f he hf =>
    apply (add_le_add he hf).trans
    simp only [boundConstant,singleDegree,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_left _ _))
        (boundConstant_nonneg 1 D zero_le_one hD e))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_right _ _))
        (boundConstant_nonneg 1 D zero_le_one hD f))
  | join b e f he hf =>
    dsimp only [boundConstant,singleDegree]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left he hD) hf
      (boundConstant_nonneg M D (zero_le_one.trans hM) hD f)
      (mul_nonneg hD (mul_nonneg (boundConstant_nonneg 1 D zero_le_one hD e)
        (pow_nonneg (zero_le_one.trans hM) _)))).trans_eq
    rw [pow_add]
    ring

end SupportedResolventWord

def actualWordRoughConstant {d : ℕ} (K CB P : ℝ) (q : ℕ × ℕ) : ℝ :=
  P * SupportedResolventWord.boundConstant 1 (((2*(d+1) : ℕ) : ℝ)^2*(2*K))
    (SupportedResolventWord.mixedRegular q) * (1+CB)

def actualWordRoughDegree (q : ℕ × ℕ) : ℕ :=
  (SupportedResolventWord.mixedRegular q).singleDegree + 2

theorem actualWordRoughConstant_nonneg {d : ℕ} (K CB P : ℝ) (q : ℕ × ℕ)
    (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP : 0 ≤ P) :
    0 ≤ actualWordRoughConstant (d := d) K CB P q := by
  unfold actualWordRoughConstant
  exact mul_nonneg (mul_nonneg hP (SupportedResolventWord.boundConstant_nonneg _ _ zero_le_one
    (by positivity) _)) (by positivity)

theorem actualWordJetConstant_le_rough {d : ℕ} (M K CB P : ℝ) (q : ℕ × ℕ)
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP : 0 ≤ P) :
    actualWordJetConstant (d := d) M K CB P q ≤
      actualWordRoughConstant (d := d) K CB P q * M^actualWordRoughDegree q := by
  have hw := SupportedResolventWord.boundConstant_le_singleDegree M
    (((2*(d+1) : ℕ) : ℝ)^2*(2*K)) hM (by positivity) (SupportedResolventWord.mixedRegular q)
  have hmax : max 1 (M^2*CB) ≤ (1+CB)*M^2 := by
    apply max_le
    · have hm := one_le_pow₀ hM (n := 2)
      nlinarith [mul_nonneg hCB (sq_nonneg M)]
    · nlinarith [sq_nonneg M]
  unfold actualWordJetConstant actualWordRoughConstant actualWordRoughDegree
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hw hP) hmax (by positivity)
    (mul_nonneg hP (mul_nonneg (SupportedResolventWord.boundConstant_nonneg _ _ zero_le_one
      (by positivity) _) (pow_nonneg (zero_le_one.trans hM) _)))).trans_eq
  rw [pow_add]
  ring

namespace SmoothTestExpression

/-- Polynomial degree after assigning a rough growth degree to each atom derivative. -/
def jetBoundDegree (d : (ℕ × ℕ) → ℕ) : SmoothTestExpression → ℕ
  | .constant _ => 0
  | .atom _ q => d q
  | .add e f => max (jetBoundDegree d e) (jetBoundDegree d f)
  | .mul e f => jetBoundDegree d e + jetBoundDegree d f
  | .conjugate e => jetBoundDegree d e

/-- The finite ordinary product-rule budget preserves polynomial growth
in the single-resolvent bound. -/
theorem jetBoundConstant_le_polynomial (C A : (ℕ × ℕ) → ℝ) (d : (ℕ × ℕ) → ℕ)
    (M : ℝ) (hM : 1 ≤ M) (hC : ∀ q, 0 ≤ C q) (hA : ∀ q, 0 ≤ A q)
    (hCA : ∀ q, C q ≤ A q*M^d q) (e : SmoothTestExpression) :
    jetBoundConstant (fun _ => C) e ≤ jetBoundConstant (fun _ => A) e*M^jetBoundDegree d e := by
  have hn (B : (ℕ × ℕ) → ℝ) (hB : ∀ q, 0 ≤ B q) (e : SmoothTestExpression) :
      0 ≤ jetBoundConstant (fun _ => B) e := by
    apply jetBoundConstant_nonneg (fun _ => B) (fun _ => True) (fun _ _ => hB)
    induction e <;> simp_all [usesJets]
  induction e with
  | constant c => simp [jetBoundConstant,jetBoundDegree]
  | atom F q => exact hCA q
  | add e f he hf =>
    apply (add_le_add he hf).trans
    simp only [jetBoundConstant,jetBoundDegree,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_left _ _)) (hn A hA e))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (le_max_right _ _)) (hn A hA f))
  | mul e f he hf =>
    apply (mul_le_mul he hf (hn C hC f)
      (mul_nonneg (hn A hA e) (pow_nonneg (zero_le_one.trans hM) _))).trans_eq
    simp only [jetBoundConstant,jetBoundDegree,pow_add]
    ring
  | conjugate e he => exact he

end SmoothTestExpression

/-- A uniform rough exponent for the finite Taylor derivative budget. -/
def actualMomentRoughDegree (n m L : ℕ) : ℕ :=
  ∑ q ∈ cumulantRectangle (L+1,L+1),
    SmoothTestExpression.jetBoundDegree actualWordRoughDegree
      (SmoothTestExpression.mixedDerivative (SmoothTestExpression.momentTemplate n m) q)

def actualMomentRoughConstant {d : ℕ} (K CB P : ℝ) (n m L : ℕ) : ℝ :=
  SmoothTestExpression.derivativeBudget (actualWordRoughConstant (d := d) K CB P)
    (SmoothTestExpression.momentTemplate n m) L

theorem actualMomentRoughConstant_nonneg {d : ℕ} (K CB P : ℝ) (n m L : ℕ)
    (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP : 0 ≤ P) :
    0 ≤ actualMomentRoughConstant (d := d) K CB P n m L :=
  SmoothTestExpression.derivativeBudget_nonneg _
    (fun q => actualWordRoughConstant_nonneg K CB P q hK hCB hP) _ _

/-- All rough constants and exponents are independent of physical dimension;
they may depend on the chosen cumulant truncation order. -/
theorem actualMomentMajorantConstant_le_rough {d : ℕ} (M K CB P : ℝ) (n m L : ℕ)
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP : 0 ≤ P) :
    actualMomentMajorantConstant (d := d) M K CB P n m L ≤
      actualMomentRoughConstant (d := d) K CB P n m L * M^actualMomentRoughDegree n m L := by
  unfold actualMomentMajorantConstant actualMomentRoughConstant SmoothTestExpression.derivativeBudget
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro q hq
  apply (SmoothTestExpression.jetBoundConstant_le_polynomial
    (actualWordJetConstant (d := d) M K CB P) (actualWordRoughConstant (d := d) K CB P)
    actualWordRoughDegree M hM
    (fun q => actualWordJetConstant_nonneg M K CB P q (zero_le_one.trans hM) hK hP)
    (fun q => actualWordRoughConstant_nonneg K CB P q hK hCB hP)
    (fun q => actualWordJetConstant_le_rough M K CB P q hM hK hCB hP) _).trans
  apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM ?_)
  · apply SmoothTestExpression.jetBoundConstant_nonneg _ (fun _ => True)
      (fun _ _ q => actualWordRoughConstant_nonneg K CB P q hK hCB hP)
    induction (SmoothTestExpression.mixedDerivative (SmoothTestExpression.momentTemplate n m) q) <;>
      simp_all [SmoothTestExpression.usesJets]
  · unfold actualMomentRoughDegree
    exact Finset.single_le_sum (fun p _ => Nat.zero_le
      (SmoothTestExpression.jetBoundDegree actualWordRoughDegree
        (SmoothTestExpression.mixedDerivative (SmoothTestExpression.momentTemplate n m) p))) hq

end PolynomialWigner
