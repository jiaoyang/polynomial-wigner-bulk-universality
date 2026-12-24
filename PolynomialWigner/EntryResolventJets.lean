import PolynomialWigner.ResolventDerivatives
import PolynomialWigner.BivariateTaylor

/-!
# Genuine mixed derivatives of resolvent expressions

Both scalar coordinates of a complex entry perturb the same inverse pencils.
The symbolic product rule is sound in each coordinate, its mixed applications
commute on evaluation, and it therefore constructs the smooth jets required
by the correlated-block cumulant expansion.
-/
noncomputable section
namespace PolynomialWigner
namespace ResolventExpression

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Evaluate all inverse pencils at a real two-coordinate perturbation. -/
def eval₂ (V W : A) (x y : ℝ) : ResolventExpression A → A
  | .constant C => C
  | .observable B => B
  | .inverse L => Ring.inverse (L - x • V - y • W)
  | .add f g => eval₂ V W x y f + eval₂ V W x y g
  | .mul f g => eval₂ V W x y f * eval₂ V W x y g

/-- The finitely many perturbed pencils appearing in the expression are units. -/
def valid₂ (V W : A) (x y : ℝ) : ResolventExpression A → Prop
  | .constant _ => True
  | .observable _ => True
  | .inverse L => IsUnit (L - x • V - y • W)
  | .add f g => valid₂ V W x y f ∧ valid₂ V W x y g
  | .mul f g => valid₂ V W x y f ∧ valid₂ V W x y g

/-- Inserting any direction creates no new inverse pencils. -/
theorem valid₂_differentiate (e : ResolventExpression A) (V W U : A) (x y : ℝ)
    (h : valid₂ V W x y e) : valid₂ V W x y (differentiate U e) := by
  induction e with
  | constant C => trivial
  | observable B => trivial
  | inverse L => exact ⟨⟨h,trivial⟩,h⟩
  | add f g hf hg => exact ⟨hf h.1,hg h.2⟩
  | mul f g hf hg => exact ⟨⟨hf h.1,h.2⟩,⟨h.1,hg h.2⟩⟩

theorem valid₂_iterate_differentiate (e : ResolventExpression A) (V W U : A)
    (x y : ℝ) (h : valid₂ V W x y e) (m : ℕ) :
    valid₂ V W x y ((differentiate U)^[m] e) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact valid₂_differentiate _ V W U x y ih

/-- The first coordinate derivative inserts the real entry direction. -/
theorem hasDerivAt_eval₂_x (e : ResolventExpression A) (V W : A) (x y : ℝ)
    (h : valid₂ V W x y e) :
    HasDerivAt (fun t : ℝ => eval₂ V W t y e)
      (eval₂ V W x y (differentiate V e)) x := by
  induction e with
  | constant C => exact hasDerivAt_const x C
  | observable B => exact hasDerivAt_const x B
  | inverse L =>
    have heq : ∀ t : ℝ, L - t • V - y • W = (L - y • W) - t • V := by
      intro t
      abel
    change IsUnit (L - x • V - y • W) at h
    simp only [eval₂,differentiate,heq]
    exact affine_inverse_hasDerivAt (L-y•W) V x (by simpa only [heq] using h)
  | add f g hf hg => exact (hf h.1).add (hg h.2)
  | mul f g hf hg => exact (hf h.1).mul (hg h.2)

/-- The second coordinate derivative inserts the imaginary entry direction. -/
theorem hasDerivAt_eval₂_y (e : ResolventExpression A) (V W : A) (x y : ℝ)
    (h : valid₂ V W x y e) :
    HasDerivAt (fun t : ℝ => eval₂ V W x t e)
      (eval₂ V W x y (differentiate W e)) y := by
  induction e with
  | constant C => exact hasDerivAt_const y C
  | observable B => exact hasDerivAt_const y B
  | inverse L => exact affine_inverse_hasDerivAt (L-x•V) W y h
  | add f g hf hg => exact (hf h.1).add (hg h.2)
  | mul f g hf hg => exact (hf h.1).mul (hg h.2)

/-- Mixed symbolic entry derivatives commute after evaluation. For an inverse,
the two resulting terms are the two possible insertion orders. -/
theorem eval₂_differentiate_commute (e : ResolventExpression A)
    (V W U T : A) (x y : ℝ) :
    eval₂ V W x y (differentiate U (differentiate T e)) =
      eval₂ V W x y (differentiate T (differentiate U e)) := by
  induction e with
  | constant C => rfl
  | observable B => rfl
  | inverse L =>
    simp only [differentiate,eval₂]
    noncomm_ring
  | add f g hf hg =>
    simp only [differentiate,eval₂] at hf hg ⊢
    rw [hf,hg]
  | mul f g hf hg =>
    simp only [differentiate,eval₂] at hf hg ⊢
    rw [hf,hg]
    abel

/-- Equality of evaluated expressions is preserved by actual coordinate
differentiation wherever all their pencils are invertible. -/
theorem eval₂_differentiate_x_congr (f g : ResolventExpression A) (V W : A)
    (hf : ∀ x y, valid₂ V W x y f) (hg : ∀ x y, valid₂ V W x y g)
    (heq : ∀ x y, eval₂ V W x y f = eval₂ V W x y g) (x y : ℝ) :
    eval₂ V W x y (differentiate V f) = eval₂ V W x y (differentiate V g) := by
  have hfun : (fun t : ℝ => eval₂ V W t y f) = fun t => eval₂ V W t y g :=
    funext (fun t => heq t y)
  have h₁ := hasDerivAt_eval₂_x f V W x y (hf x y)
  rw [hfun] at h₁
  exact h₁.unique (hasDerivAt_eval₂_x g V W x y (hg x y))

/-- One imaginary derivative passes through any number of real derivatives. -/
theorem eval₂_differentiate_y_iterate_x (e : ResolventExpression A) (V W : A)
    (h : ∀ x y, valid₂ V W x y e) (m : ℕ) (x y : ℝ) :
    eval₂ V W x y (differentiate W ((differentiate V)^[m] e)) =
      eval₂ V W x y ((differentiate V)^[m] (differentiate W e)) := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [eval₂_differentiate_commute]
    apply eval₂_differentiate_x_congr
      (differentiate W ((differentiate V)^[m] e))
      ((differentiate V)^[m] (differentiate W e)) V W
    · intro s t
      exact valid₂_differentiate _ V W W s t
        (valid₂_iterate_differentiate e V W V s t (h s t) m)
    · intro s t
      exact valid₂_iterate_differentiate _ V W V s t
        (valid₂_differentiate e V W W s t (h s t)) m
    · exact ih

/-- The canonical mixed derivative expression: real derivatives outside the
imaginary derivatives. The preceding theorem proves either recursion order. -/
def mixedDerivative (e : ResolventExpression A) (V W : A) (p : ℕ × ℕ) :
    ResolventExpression A := (differentiate V)^[p.1] ((differentiate W)^[p.2] e)

theorem valid₂_mixedDerivative (e : ResolventExpression A) (V W : A)
    (x y : ℝ) (h : valid₂ V W x y e) (p : ℕ × ℕ) :
    valid₂ V W x y (mixedDerivative e V W p) :=
  valid₂_iterate_differentiate _ V W V x y
    (valid₂_iterate_differentiate e V W W x y h p.2) p.1

/-- Actual first-coordinate derivatives of the canonical mixed family. -/
theorem mixedDerivative_hasDerivAt_x (e : ResolventExpression A) (V W : A)
    (h : ∀ x y, valid₂ V W x y e) (p : ℕ × ℕ) (x y : ℝ) :
    HasDerivAt (fun t => eval₂ V W t y (mixedDerivative e V W p))
      (eval₂ V W x y (mixedDerivative e V W (p.1+1,p.2))) x := by
  simpa only [mixedDerivative,Function.iterate_succ_apply'] using
    hasDerivAt_eval₂_x (mixedDerivative e V W p) V W x y
      (valid₂_mixedDerivative e V W x y (h x y) p)

/-- Actual second-coordinate derivatives of the canonical mixed family. -/
theorem mixedDerivative_hasDerivAt_y (e : ResolventExpression A) (V W : A)
    (h : ∀ x y, valid₂ V W x y e) (p : ℕ × ℕ) (x y : ℝ) :
    HasDerivAt (fun t => eval₂ V W x t (mixedDerivative e V W p))
      (eval₂ V W x y (mixedDerivative e V W (p.1,p.2+1))) y := by
  have hd := hasDerivAt_eval₂_y (mixedDerivative e V W p) V W x y
    (valid₂_mixedDerivative e V W x y (h x y) p)
  have hc := eval₂_differentiate_y_iterate_x ((differentiate W)^[p.2] e) V W
    (fun s t => valid₂_iterate_differentiate e V W W s t (h s t) p.2) p.1 x y
  simpa only [mixedDerivative,Function.iterate_succ_apply',hc] using hd

/-- Applying any continuous real-linear observable (entries, normalized
traces, or their real/imaginary components) constructs a genuine smooth jet. -/
def smoothJet (e : ResolventExpression A) (V W : A)
    (h : ∀ x y, valid₂ V W x y e) (φ : A →L[ℝ] ℂ) : BivariateSmoothJet where
  value p x y := φ (eval₂ V W x y (mixedDerivative e V W p))
  deriv_x p x y := φ.hasFDerivAt.comp_hasDerivAt x (mixedDerivative_hasDerivAt_x e V W h p x y)
  deriv_y p x y := φ.hasFDerivAt.comp_hasDerivAt y (mixedDerivative_hasDerivAt_y e V W h p x y)

end ResolventExpression
/-- Polynomial expressions in smooth trace observables and their conjugates.
The atom index records an actual mixed derivative, rather than a formal
independent variable. -/
inductive SmoothTestExpression where
  | constant : ℂ → SmoothTestExpression
  | atom : BivariateSmoothJet → (ℕ × ℕ) → SmoothTestExpression
  | add : SmoothTestExpression → SmoothTestExpression → SmoothTestExpression
  | mul : SmoothTestExpression → SmoothTestExpression → SmoothTestExpression
  | conjugate : SmoothTestExpression → SmoothTestExpression

namespace SmoothTestExpression

def eval (x y : ℝ) : SmoothTestExpression → ℂ
  | .constant c => c
  | .atom F p => F.value p x y
  | .add e f => eval x y e + eval x y f
  | .mul e f => eval x y e * eval x y f
  | .conjugate e => star (eval x y e)

/-- Differentiate in the real (`false`) or imaginary (`true`) direction. -/
def differentiate (imaginary : Bool) : SmoothTestExpression → SmoothTestExpression
  | .constant _ => .constant 0
  | .atom F p => .atom F (if imaginary then (p.1,p.2+1) else (p.1+1,p.2))
  | .add e f => .add (differentiate imaginary e) (differentiate imaginary f)
  | .mul e f => .add (.mul (differentiate imaginary e) f) (.mul e (differentiate imaginary f))
  | .conjugate e => .conjugate (differentiate imaginary e)

theorem hasDerivAt_eval_x (e : SmoothTestExpression) (x y : ℝ) :
    HasDerivAt (fun t => eval t y e) (eval x y (differentiate false e)) x := by
  induction e with
  | constant c => exact hasDerivAt_const x c
  | atom F p => exact F.deriv_x p x y
  | add e f he hf => exact he.add hf
  | mul e f he hf => exact he.mul hf
  | conjugate e he =>
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x he

theorem hasDerivAt_eval_y (e : SmoothTestExpression) (x y : ℝ) :
    HasDerivAt (fun t => eval x t e) (eval x y (differentiate true e)) y := by
  induction e with
  | constant c => exact hasDerivAt_const y c
  | atom F p => exact F.deriv_y p x y
  | add e f he hf => exact he.add hf
  | mul e f he hf => exact he.mul hf
  | conjugate e he =>
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y he

theorem eval_differentiate_commute (e : SmoothTestExpression) (x y : ℝ) :
    eval x y (differentiate true (differentiate false e)) =
      eval x y (differentiate false (differentiate true e)) := by
  induction e with
  | constant c => rfl
  | atom F p => rfl
  | add e f he hf => simp only [differentiate,eval,he,hf]
  | mul e f he hf =>
    simp only [differentiate,eval] at he hf ⊢
    rw [he,hf]
    ring
  | conjugate e he => simpa only [differentiate,eval] using congrArg star he

theorem eval_differentiate_x_congr (e f : SmoothTestExpression)
    (h : ∀ x y, eval x y e = eval x y f) (x y : ℝ) :
    eval x y (differentiate false e) = eval x y (differentiate false f) := by
  have hfun : (fun t => eval t y e) = fun t => eval t y f := funext (fun t => h t y)
  have hd := hasDerivAt_eval_x e x y
  rw [hfun] at hd
  exact hd.unique (hasDerivAt_eval_x f x y)

theorem eval_differentiate_y_iterate_x (e : SmoothTestExpression) (m : ℕ) (x y : ℝ) :
    eval x y (differentiate true ((differentiate false)^[m] e)) =
      eval x y ((differentiate false)^[m] (differentiate true e)) := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',eval_differentiate_commute]
    exact eval_differentiate_x_congr _ _ ih x y

def mixedDerivative (e : SmoothTestExpression) (p : ℕ × ℕ) : SmoothTestExpression :=
  (differentiate false)^[p.1] ((differentiate true)^[p.2] e)

/-- Every finite polynomial in smooth traces and their conjugates has a
certified mixed derivative family. In particular this handles the high-moment
test function used in (3.57). -/
def smoothJet (e : SmoothTestExpression) : BivariateSmoothJet where
  value p x y := eval x y (mixedDerivative e p)
  deriv_x p x y := by
    simpa only [mixedDerivative,Function.iterate_succ_apply'] using
      hasDerivAt_eval_x (mixedDerivative e p) x y
  deriv_y p x y := by
    have hd := hasDerivAt_eval_y (mixedDerivative e p) x y
    have hc := eval_differentiate_y_iterate_x ((differentiate true)^[p.2] e) p.1 x y
    simpa only [mixedDerivative,Function.iterate_succ_apply',hc] using hd

@[simp] theorem smoothJet_value_zero (e : SmoothTestExpression) (x y : ℝ) :
    e.smoothJet.value (0,0) x y = eval x y e := rfl

def power (e : SmoothTestExpression) : ℕ → SmoothTestExpression
  | 0 => .constant 1
  | q+1 => .mul (power e q) e

@[simp] theorem eval_power (e : SmoothTestExpression) (q : ℕ) (x y : ℝ) :
    eval x y (power e q) = eval x y e ^ q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [power,eval,ih,pow_succ]

def sum : List SmoothTestExpression → SmoothTestExpression
  | [] => .constant 0
  | e :: l => .add e (sum l)

@[simp] theorem eval_sum (l : List SmoothTestExpression) (x y : ℝ) :
    eval x y (sum l) = (l.map (eval x y)).sum := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [sum,eval,ih]

/-- The high-moment test `conj(t_a) (1+sum |t_b|²)^q`, which equals
`conj(t_a) Z^(2q)` for the article's positive trace size `Z`. -/
def highMomentTest (F : BivariateSmoothJet) (l : List BivariateSmoothJet) (q : ℕ) :
    SmoothTestExpression :=
  .mul (.conjugate (.atom F (0,0)))
    (power (.add (.constant 1)
      (sum (l.map (fun G => .mul (.atom G (0,0)) (.conjugate (.atom G (0,0))))))) q)

/-- Its zeroth derivative is the actual high-moment test function; all higher
mixed derivatives are furnished by `smoothJet`. -/
theorem highMomentTest_value (F : BivariateSmoothJet) (l : List BivariateSmoothJet)
    (q : ℕ) (x y : ℝ) :
    (highMomentTest F l q).smoothJet.value (0,0) x y =
      star (F.value (0,0) x y) *
        (1 + (l.map (fun G => (‖G.value (0,0) x y‖ ^ 2 : ℝ))).sum : ℂ) ^ q := by
  simp only [smoothJet_value_zero,highMomentTest,eval,eval_power,eval_sum,List.map_map]
  simp only [Function.comp_def,eval,Complex.star_def,Complex.mul_conj']
  have hc : (l.map (fun G => (‖G.value (0,0) x y‖ ^ 2 : ℂ))).sum =
      ((l.map (fun G => (‖G.value (0,0) x y‖ ^ 2 : ℝ))).sum : ℝ) := by
    induction l with
    | nil => simp
    | cons G l ih => simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_pow,ih]
  rw [hc]

end SmoothTestExpression
end PolynomialWigner
