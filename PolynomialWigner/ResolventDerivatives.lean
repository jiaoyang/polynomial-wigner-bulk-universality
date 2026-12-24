import PolynomialWigner.Schur
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Entry perturbations and derivatives of every order

The identities here implement the repeated insertion argument in (3.24)
and the finite resolvent expansion used for Taylor remainders in Lemma 3.11.
They concern actual inverses and actual iterated derivatives.
-/

noncomputable section

namespace PolynomialWigner

open scoped BigOperators Topology

section ExactExpansion

variable {A : Type*} [Ring A]

/-- The one-step resolvent identity for an arbitrary additive perturbation. -/
theorem perturbed_inverse_eq (L V G H : A)
    (hG : G * L = 1) (hH : (L - V) * H = 1) :
    H = G + G * V * H := by
  have h := inverse_difference L (L - V) G H hG hH
  have hsub : L - V - L = -V := by abel
  rw [hsub, mul_neg, neg_mul] at h
  calc
    H = G - (G - H) := by abel
    _ = G + G * V * H := by rw [h]; simp

/-- A finite expansion with an exact remainder; no convergence of a series
and no smallness assumption are needed. -/
theorem perturbed_inverse_finite_expansion (L V G H : A)
    (hG : G * L = 1) (hH : (L - V) * H = 1) (m : ℕ) :
    H = (∑ j ∈ Finset.range m, (G * V) ^ j * G) + (G * V) ^ m * H := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc
      H = (∑ j ∈ Finset.range m, (G * V) ^ j * G) + (G * V) ^ m * H := ih
      _ = _ := by
        conv_lhs => rhs; rhs; rw [perturbed_inverse_eq L V G H hG hH]
        noncomm_ring

/-- Woodbury's inverse update, with the small inverse on the supported
coordinates represented algebraically by `Q`. -/
theorem supported_inverse_update (L G P V Q H : A)
    (hG : G * L = 1) (hH : (L - V) * H = 1)
    (hVP : V * P = V) (hPV : P * V = V)
    (hQ : Q * (1 - P * G * P * V) = 1) :
    H = G + G * P * V * Q * P * G := by
  have hstep := perturbed_inverse_eq L V G H hG hH
  have hcompressed : (1 - P * G * P * V) * (P * H) = P * G := by
    calc
      _ = P * H - P * G * V * H := by
        simp only [sub_mul, one_mul, mul_assoc]
        rw [← mul_assoc V P H, hVP, ← mul_assoc P V H, hPV]
      _ = P * G := by
        have hh := congrArg (fun T => P * T) hstep
        change P * H = P * (G + G * V * H) at hh
        rw [mul_add, ← mul_assoc, ← mul_assoc] at hh
        rw [hh]
        abel
  have hPH : P * H = Q * P * G := by
    calc
      P * H = (Q * (1 - P * G * P * V)) * (P * H) := by rw [hQ, one_mul]
      _ = Q * P * G := by rw [mul_assoc, hcompressed, mul_assoc]
  rw [hstep]
  congr 1
  calc
    G * V * H = G * V * (P * H) := by
      simp only [mul_assoc]
      rw [← mul_assoc V P H, hVP]
    _ = G * P * V * Q * P * G := by rw [hPH]; simp only [mul_assoc, hPV]

end ExactExpansion

section Derivatives

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

/-- The derivative under a real or complex entry perturbation. -/
theorem affine_inverse_hasDerivAt (L V : A) (z : 𝕜)
    (hz : IsUnit (L - z • V)) :
    HasDerivAt (fun w : 𝕜 => Ring.inverse (L - w • V))
      (Ring.inverse (L - z • V) * V * Ring.inverse (L - z • V)) z := by
  obtain ⟨u, hu⟩ := hz
  have hlin : HasDerivAt (fun w : 𝕜 => L - w • V) (-V) z := by
    simpa using (hasDerivAt_const z L).sub ((hasDerivAt_id z).smul_const V)
  have hc := (hasFDerivAt_ringInverse (𝕜 := 𝕜) u).comp_hasDerivAt_of_eq z hlin hu
  simpa only [Function.comp_def, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, mul_neg, neg_mul, neg_neg,
    ← Ring.inverse_unit, hu] using hc

/-- A word with `m` inserted direction matrices. -/
def resolventWord (G V : A) (m : ℕ) : A := (G * V) ^ m * G

omit [NormedAlgebra 𝕜 A] [CompleteSpace A] in
theorem resolventWord_succ (G V : A) (m : ℕ) :
    resolventWord G V (m + 1) = G * V * resolventWord G V m := by
  simp only [resolventWord, pow_succ', mul_assoc]

/-- Differentiating an insertion word creates one more insertion, with the
number of available insertion places as coefficient. -/
theorem resolventWord_hasDerivAt (L V : A) (z : 𝕜)
    (hz : IsUnit (L - z • V)) (m : ℕ) :
    HasDerivAt (fun w : 𝕜 => resolventWord (Ring.inverse (L - w • V)) V m)
      ((m + 1 : 𝕜) • resolventWord (Ring.inverse (L - z • V)) V (m + 1)) z := by
  let G : 𝕜 → A := fun w => Ring.inverse (L - w • V)
  have hG : HasDerivAt G (G z * V * G z) z := affine_inverse_hasDerivAt L V z hz
  induction m with
  | zero => simpa [resolventWord, G] using hG
  | succ m ih =>
    have hd := (hG.mul_const V).mul ih
    simp only [resolventWord_succ] at hd ⊢
    convert hd using 1
    simp only [smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [G, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

/-- The actual iterated derivative of the inverse of a linear pencil.
This is the all-order version of (3.24), including the factorial. -/
theorem pencil_inverse_iteratedDeriv (L V : A) (m : ℕ) (z : 𝕜)
    (hz : IsUnit (L - z • V)) :
    iteratedDeriv m (fun w : 𝕜 => Ring.inverse (L - w • V)) z =
      (m.factorial : 𝕜) • resolventWord (Ring.inverse (L - z • V)) V m := by
  induction m generalizing z with
  | zero => simp [iteratedDeriv_zero, resolventWord]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hevent : ∀ᶠ w in 𝓝 z, IsUnit (L - w • V) :=
      ((Units.isOpen.preimage (continuous_const.sub (continuous_id.smul continuous_const))).mem_nhds hz)
    have heq : iteratedDeriv m (fun w : 𝕜 => Ring.inverse (L - w • V)) =ᶠ[𝓝 z]
        (fun w => (m.factorial : 𝕜) • resolventWord (Ring.inverse (L - w • V)) V m) :=
      hevent.mono (fun w hw => ih w hw)
    rw [heq.deriv_eq]
    rw [((resolventWord_hasDerivAt L V z hz m).const_smul (m.factorial : 𝕜)).deriv]
    rw [smul_smul, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    push_cast
    ring

end Derivatives

section ResolventExpressions

/-- A finite expression built from constant matrices and affine resolvents.
Different spectral parameters are represented by different constant pencils. -/
inductive ResolventExpression (A : Type*) where
  | constant : A → ResolventExpression A
  | observable : A → ResolventExpression A
  | inverse : A → ResolventExpression A
  | add : ResolventExpression A → ResolventExpression A → ResolventExpression A
  | mul : ResolventExpression A → ResolventExpression A → ResolventExpression A

namespace ResolventExpression

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

/-- Evaluate at the common perturbed entry. -/
def eval (V : A) (t : 𝕜) : ResolventExpression A → A
  | .constant C => C
  | .observable B => B
  | .inverse L => Ring.inverse (L - t • V)
  | .add f g => eval V t f + eval V t g
  | .mul f g => eval V t f * eval V t g

/-- Every inverse appearing in the expression is an actual inverse. -/
def valid (V : A) (t : 𝕜) : ResolventExpression A → Prop
  | .constant _ => True
  | .observable _ => True
  | .inverse L => IsUnit (L - t • V)
  | .add f g => valid V t f ∧ valid V t g
  | .mul f g => valid V t f ∧ valid V t g

/-- Formal entry differentiation inserts one direction between two copies
of the differentiated resolvent and uses the exact product rule. -/
def differentiate (V : A) : ResolventExpression A → ResolventExpression A
  | .constant _ => .constant 0
  | .observable _ => .constant 0
  | .inverse L => .mul (.mul (.inverse L) (.constant V)) (.inverse L)
  | .add f g => .add (differentiate V f) (differentiate V g)
  | .mul f g => .add (.mul (differentiate V f) g) (.mul f (differentiate V g))

omit [CompleteSpace A] in
theorem valid_differentiate (e : ResolventExpression A) (V : A) (t : 𝕜)
    (h : valid V t e) : valid V t (differentiate V e) := by
  induction e with
  | constant C => trivial
  | observable B => trivial
  | inverse L => exact ⟨⟨h, trivial⟩, h⟩
  | add f g hf hg => exact ⟨hf h.1, hg h.2⟩
  | mul f g hf hg => exact ⟨⟨hf h.1, h.2⟩, ⟨h.1, hg h.2⟩⟩

omit [CompleteSpace A] in
theorem valid_iterate_differentiate (e : ResolventExpression A) (V : A) (t : 𝕜)
    (h : valid V t e) (m : ℕ) : valid V t ((differentiate V)^[m] e) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact valid_differentiate _ V t ih

theorem isOpen_valid (e : ResolventExpression A) (V : A) :
    IsOpen {t : 𝕜 | valid V t e} := by
  induction e with
  | constant C => exact isOpen_univ
  | observable B => exact isOpen_univ
  | inverse L =>
    exact Units.isOpen.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  | add f g hf hg => exact hf.inter hg
  | mul f g hf hg => exact hf.inter hg

/-- Soundness of the differentiation rule: it is the actual derivative
of the matrix expression, not an assumed symbolic identity. -/
theorem hasDerivAt_eval (e : ResolventExpression A) (V : A) (t : 𝕜)
    (h : valid V t e) :
    HasDerivAt (fun s : 𝕜 => eval V s e) (eval V t (differentiate V e)) t := by
  induction e with
  | constant C => exact hasDerivAt_const t C
  | observable B => exact hasDerivAt_const t B
  | inverse L => exact affine_inverse_hasDerivAt L V t h
  | add f g hf hg => exact (hf h.1).add (hg h.2)
  | mul f g hf hg => exact (hf h.1).mul (hg h.2)

/-- Soundness at every derivative order for every finite resolvent
expression. It applies directly to differentiated trace observables after
the finite trace is expanded into sums and products of entries. -/
theorem iteratedDeriv_eval (e : ResolventExpression A) (V : A) (m : ℕ) (t : 𝕜)
    (h : valid V t e) :
    iteratedDeriv m (fun s : 𝕜 => eval V s e) t =
      eval V t ((differentiate V)^[m] e) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hevent : ∀ᶠ s in 𝓝 t, valid V s e := (isOpen_valid e V).mem_nhds h
    have heq : iteratedDeriv m (fun s : 𝕜 => eval V s e) =ᶠ[𝓝 t]
        (fun s => eval V s ((differentiate V)^[m] e)) :=
      hevent.mono (fun s hs => ih s hs)
    rw [heq.deriv_eq]
    exact (hasDerivAt_eval _ V t (valid_iterate_differentiate e V t h m)).deriv

/-- Maximum number of regular observables in any expanded monomial.
This counts the long blocks that can occur after a trace is cut. -/
def regularDegree : ResolventExpression A → ℕ
  | .constant _ => 0
  | .observable _ => 1
  | .inverse _ => 0
  | .add f g => max (regularDegree f) (regularDegree g)
  | .mul f g => regularDegree f + regularDegree g

omit [CompleteSpace A] in
/-- Differentiation adds bounded single-resolvent pieces but creates no
additional regular observable. This is why the exponent in (3.47) can
be chosen independently of the derivative order. -/
theorem regularDegree_differentiate_le (e : ResolventExpression A) (V : A) :
    regularDegree (differentiate V e) ≤ regularDegree e := by
  induction e with
  | constant C => exact le_rfl
  | observable B => exact Nat.zero_le _
  | inverse L => exact le_rfl
  | add f g hf hg => exact max_le_max hf hg
  | mul f g hf hg =>
    exact max_le (Nat.add_le_add_right hf _) (Nat.add_le_add_left hg _)

omit [CompleteSpace A] in
theorem regularDegree_iterate_differentiate_le (e : ResolventExpression A) (V : A) (m : ℕ) :
    regularDegree ((differentiate V)^[m] e) ≤ regularDegree e := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (regularDegree_differentiate_le _ V).trans ih

end ResolventExpression

end ResolventExpressions

section SmallPerturbations

variable {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]

/-- The inverse on the supported coordinate space is uniformly bounded
as soon as the perturbation has norm at most one half. -/
theorem norm_inverse_one_sub_le_two (T : A) (hT : ‖T‖ ≤ 1 / 2) :
    ‖Ring.inverse (1 - T)‖ ≤ 2 := by
  have hsmall : ‖T‖ < 1 := by linarith
  rw [NormedRing.inverse_one_sub T hsmall]
  change ‖∑' k : ℕ, T ^ k‖ ≤ 2
  have hgeom := tsum_geometric_le_of_norm_lt_one T hsmall
  simp only [norm_one, sub_self, zero_add] at hgeom
  apply hgeom.trans
  rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖T‖) (by norm_num : (0 : ℝ) < 2)]
  norm_num
  linarith

/-- Quantitative deterministic version of the supported resolvent update
in (3.46). The factors `GP` and `PG` retain the row and column information. -/
theorem norm_supported_inverse_difference_le (L G P V H : A)
    (hG : G * L = 1) (hH : (L - V) * H = 1)
    (hVP : V * P = V) (hPV : P * V = V)
    (hsmall : ‖P * G * P * V‖ ≤ 1 / 2) :
    ‖H - G‖ ≤ 2 * ‖G * P‖ * ‖V‖ * ‖P * G‖ := by
  let T := P * G * P * V
  have hT : ‖T‖ < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hunit : IsUnit (1 - T) := ⟨Units.oneSub T hT, Units.val_oneSub T hT⟩
  have hupdate := supported_inverse_update L G P V (Ring.inverse (1 - T)) H
    hG hH hVP hPV (Ring.inverse_mul_cancel _ hunit)
  have hdiff : H - G = (G * P * V) * Ring.inverse (1 - T) * (P * G) := by
    rw [hupdate]
    noncomm_ring
  rw [hdiff]
  calc
    _ ≤ (‖G * P‖ * ‖V‖) * ‖Ring.inverse (1 - T)‖ * ‖P * G‖ := by
      apply (norm_mul_le _ _).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖G * P‖ * ‖V‖) * 2 * ‖P * G‖ := by
      gcongr
      exact norm_inverse_one_sub_le_two T hsmall
    _ = _ := by ring

omit [CompleteSpace A] in
/-- An exact finite Taylor remainder is controlled by a power of the
perturbation, with the last resolvent left unexpanded. -/
theorem norm_inverse_expansion_remainder_le (L V G H : A)
    (hG : G * L = 1) (hH : (L - V) * H = 1) (m : ℕ) :
    ‖H - ∑ j ∈ Finset.range m, (G * V) ^ j * G‖ ≤
      (‖G‖ * ‖V‖) ^ m * ‖H‖ := by
  have hexp := perturbed_inverse_finite_expansion L V G H hG hH m
  have hdiff : H - ∑ j ∈ Finset.range m, (G * V) ^ j * G = (G * V) ^ m * H := by
    apply sub_eq_iff_eq_add.mpr
    simpa only [add_comm] using hexp
  rw [hdiff]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) _)

end SmallPerturbations

section MatrixDerivatives

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- All real derivatives under a physical entry perturbation of a complex
matrix. This applies to both real and imaginary Wigner coordinates. -/
theorem matrix_entry_inverse_iteratedDeriv (L V : Matrix n n ℂ) (m : ℕ) (t : ℝ)
    (ht : (L - t • V).det ≠ 0) :
    iteratedDeriv m (fun s : ℝ => (L - s • V)⁻¹) t =
      (m.factorial : ℝ) • (((L - t • V)⁻¹ * V) ^ m * (L - t • V)⁻¹) := by
  simpa only [resolventWord, ← Matrix.nonsing_inv_eq_ringInverse] using
    pencil_inverse_iteratedDeriv L V m t
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))

end MatrixDerivatives

end PolynomialWigner
