import PolynomialWigner.SupportedCutBounds

/-!
# All-order cuts with two regular observables

Differentiating a three-resolvent block leaves either one three-resolvent
block or two two-resolvent blocks. A two-component grading proves this
structural statement and yields a dimension-free local bound linear in
`triple + leftPair * rightPair` at every derivative order.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

inductive ThreeResolventWord where
  | single : Fin 3 → ThreeResolventWord
  | pair : Bool → ThreeResolventWord
  | triple : ThreeResolventWord
  | add : ThreeResolventWord → ThreeResolventWord → ThreeResolventWord
  | join : Bool → ThreeResolventWord → ThreeResolventWord → ThreeResolventWord

namespace ThreeResolventWord

def eval {A : Type*} [Add A] [Mul A] (G : Fin 3 → A) (Y : Bool → A) (Z : A)
    (U : Bool → A) : ThreeResolventWord → A
  | .single s => G s
  | .pair b => Y b
  | .triple => Z
  | .add e f => eval G Y Z U e + eval G Y Z U f
  | .join b e f => eval G Y Z U e * U b * eval G Y Z U f

def differentiate (b : Bool) : ThreeResolventWord → ThreeResolventWord
  | .single s => .join b (.single s) (.single s)
  | .pair false => .add (.join b (.single 0) (.pair false)) (.join b (.pair false) (.single 1))
  | .pair true => .add (.join b (.single 1) (.pair true)) (.join b (.pair true) (.single 2))
  | .triple => .add (.add (.join b (.single 0) .triple) (.join b (.pair false) (.pair true)))
      (.join b .triple (.single 2))
  | .add e f => .add (differentiate b e) (differentiate b f)
  | .join c e f => .add (.join c (differentiate b e) f) (.join c e (differentiate b f))

/-- Which of the two fixed observables occur in each monomial. -/
inductive Kind where
  | plain | left | right | both

/-- Products allowed when neither observable is duplicated. -/
inductive Product : Kind → Kind → Kind → Prop where
  | plain_plain : Product .plain .plain .plain
  | plain_left : Product .plain .left .left
  | left_plain : Product .left .plain .left
  | plain_right : Product .plain .right .right
  | right_plain : Product .right .plain .right
  | plain_both : Product .plain .both .both
  | both_plain : Product .both .plain .both
  | left_right : Product .left .right .both
  | right_left : Product .right .left .both

/-- Exact observable content, preserved under differentiation. -/
inductive Homogeneous : ThreeResolventWord → Kind → Prop where
  | single (s) : Homogeneous (.single s) .plain
  | left : Homogeneous (.pair false) .left
  | right : Homogeneous (.pair true) .right
  | triple : Homogeneous .triple .both
  | add {e f q} : Homogeneous e q → Homogeneous f q → Homogeneous (.add e f) q
  | join {e f p q r} (b) : Product p q r → Homogeneous e p → Homogeneous f q →
      Homogeneous (.join b e f) r

theorem Homogeneous.differentiate {e : ThreeResolventWord} {q : Kind}
    (h : Homogeneous e q) (b : Bool) : Homogeneous (differentiate b e) q := by
  induction h with
  | single s => exact .join b .plain_plain (.single s) (.single s)
  | left => exact .add (.join b .plain_left (.single 0) .left) (.join b .left_plain .left (.single 1))
  | right => exact .add (.join b .plain_right (.single 1) .right) (.join b .right_plain .right (.single 2))
  | triple => exact .add (.add (.join b .plain_both (.single 0) .triple)
      (.join b .left_right .left .right)) (.join b .both_plain .triple (.single 2))
  | add he hf ihe ihf => exact .add ihe ihf
  | join c hp he hf ihe ihf => exact .add (.join c hp ihe hf) (.join c hp he ihf)

theorem Homogeneous.iterate {e : ThreeResolventWord} {q : Kind}
    (h : Homogeneous e q) (b : Bool) (m : ℕ) : Homogeneous ((ThreeResolventWord.differentiate b)^[m] e) q := by
  induction m with
  | zero => exact h
  | succ m ih => simpa only [Function.iterate_succ_apply'] using ih.differentiate b

def mixedTriple (q : ℕ × ℕ) : ThreeResolventWord :=
  (differentiate false)^[q.1] ((differentiate true)^[q.2] .triple)

theorem mixedTriple_homogeneous (q : ℕ × ℕ) : Homogeneous (mixedTriple q) .both :=
  (Homogeneous.triple.iterate true q.2).iterate false q.1

def weight (A B T : ℝ) : Kind → ℝ
  | .plain => 1
  | .left => A
  | .right => B
  | .both => T+A*B

theorem weight_nonneg (A B T : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (q : Kind) :
    0 ≤ weight A B T q := by cases q <;> simp only [weight] <;> positivity

theorem Product.weight_mul_le {p q r : Kind} (h : Product p q r)
    (A B T : ℝ) (hT : 0 ≤ T) : weight A B T p * weight A B T q ≤ weight A B T r := by
  cases h <;> simp only [weight,one_mul,mul_one] <;> nlinarith

def boundConstant (M D : ℝ) : ThreeResolventWord → ℝ
  | .single _ => M
  | .pair _ => 1
  | .triple => 1
  | .add e f => boundConstant M D e + boundConstant M D f
  | .join _ e f => D*boundConstant M D e*boundConstant M D f

theorem boundConstant_nonneg (M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) (e : ThreeResolventWord) :
    0 ≤ boundConstant M D e := by
  induction e with
  | single s => exact hM
  | pair b => exact zero_le_one
  | triple => exact zero_le_one
  | add e f he hf => exact add_nonneg he hf
  | join b e f he hf => exact mul_nonneg (mul_nonneg hD he) hf

/-- All-order restricted cut estimate. Only endpoints in the fixed entry
support are involved, and two long pair blocks never proliferate. -/
theorem norm_eval_restricted {n R : Type*} [Fintype n] [NormedRing R]
    {e : ThreeResolventWord} {q : Kind} (he : Homogeneous e q)
    (G : Fin 3 → Matrix n n R) (Y : Bool → Matrix n n R) (Z : Matrix n n R)
    (U : Bool → Matrix n n R) (S : Finset n) (M D A B T : ℝ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hG : ∀ s, ∀ i ∈ S, ∀ j ∈ S, ‖G s i j‖ ≤ M)
    (hY0 : ∀ i ∈ S, ∀ j ∈ S, ‖Y false i j‖ ≤ A)
    (hY1 : ∀ i ∈ S, ∀ j ∈ S, ‖Y true i j‖ ≤ B)
    (hZ : ∀ i ∈ S, ∀ j ∈ S, ‖Z i j‖ ≤ T)
    (hU : ∀ b i j, i ∉ S ∨ j ∉ S → U b i j = 0)
    (hUb : ∀ b i j, ‖U b i j‖ ≤ D) (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) :
    ‖eval G Y Z U e i j‖ ≤ boundConstant M ((S.card : ℝ)^2*D) e * weight A B T q := by
  have hSD : 0 ≤ (S.card : ℝ)^2*D := mul_nonneg (sq_nonneg _) hD
  induction he generalizing i j with
  | single s => simpa only [eval,boundConstant,weight,mul_one] using hG s i hi j hj
  | left => simpa only [eval,boundConstant,weight,one_mul] using hY0 i hi j hj
  | right => simpa only [eval,boundConstant,weight,one_mul] using hY1 i hi j hj
  | triple =>
    simp only [eval,boundConstant,weight,one_mul]
    exact (hZ i hi j hj).trans (le_add_of_nonneg_right (mul_nonneg hA hB))
  | add he hf ihe ihf =>
    exact (norm_add_le _ _).trans ((add_le_add (ihe i hi j hj) (ihf i hi j hj)).trans_eq (by
      simp only [boundConstant,add_mul]))
  | @join e f p q r b hp he hf ihe ihf =>
    have hCe := boundConstant_nonneg M _ hM hSD e
    have hCf := boundConstant_nonneg M _ hM hSD f
    apply (SupportedResolventWord.norm_supported_sandwich_restricted (eval G Y Z U e) (U b) (eval G Y Z U f)
      S (hU b) (boundConstant M _ e*weight A B T p) D (boundConstant M _ f*weight A B T q)
      (mul_nonneg hCe (weight_nonneg A B T hA hB hT p)) hD
      ihe (hUb b) ihf i j hi hj).trans
    calc
      _ = ((S.card : ℝ)^2*D*boundConstant M _ e*boundConstant M _ f)*
          (weight A B T p*weight A B T q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp.weight_mul_le A B T hT) (by positivity)

/-- Every differentiated triple has one triple contribution or one product
of the two original pair contributions, independently of derivative order. -/
theorem norm_mixedTriple_restricted {n R : Type*} [Fintype n] [NormedRing R]
    (q : ℕ × ℕ) (G : Fin 3 → Matrix n n R) (Y : Bool → Matrix n n R) (Z : Matrix n n R)
    (U : Bool → Matrix n n R) (S : Finset n) (M D A B T : ℝ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hG : ∀ s, ∀ i ∈ S, ∀ j ∈ S, ‖G s i j‖ ≤ M)
    (hY0 : ∀ i ∈ S, ∀ j ∈ S, ‖Y false i j‖ ≤ A)
    (hY1 : ∀ i ∈ S, ∀ j ∈ S, ‖Y true i j‖ ≤ B)
    (hZ : ∀ i ∈ S, ∀ j ∈ S, ‖Z i j‖ ≤ T)
    (hU : ∀ b i j, i ∉ S ∨ j ∉ S → U b i j = 0)
    (hUb : ∀ b i j, ‖U b i j‖ ≤ D) (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) :
    ‖eval G Y Z U (mixedTriple q) i j‖ ≤
      boundConstant M ((S.card : ℝ)^2*D) (mixedTriple q) * (T+A*B) :=
  norm_eval_restricted (mixedTriple_homogeneous q) G Y Z U S M D A B T
    hM hD hA hB hT hG hY0 hY1 hZ hU hUb i hi j hj

section Derivatives
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Product-rule soundness of the three-resolvent cut grammar. -/
theorem hasDerivAt_eval (e : ThreeResolventWord) (G : Fin 3 → ℝ → A)
    (Y : Bool → ℝ → A) (Z : ℝ → A) (U : Bool → A) (b : Bool) (x : ℝ)
    (hG : ∀ s, HasDerivAt (G s) (G s x*U b*G s x) x)
    (hY0 : HasDerivAt (Y false) (G 0 x*U b*Y false x+Y false x*U b*G 1 x) x)
    (hY1 : HasDerivAt (Y true) (G 1 x*U b*Y true x+Y true x*U b*G 2 x) x)
    (hZ : HasDerivAt Z ((G 0 x*U b*Z x+Y false x*U b*Y true x)+Z x*U b*G 2 x) x) :
    HasDerivAt (fun t => eval (fun s => G s t) (fun s => Y s t) (Z t) U e)
      (eval (fun s => G s x) (fun s => Y s x) (Z x) U (differentiate b e)) x := by
  induction e with
  | single s => exact hG s
  | pair c => cases c; exact hY0; exact hY1
  | triple => exact hZ
  | add e f he hf => exact he.add hf
  | join c e f he hf => simpa only [differentiate,eval] using (he.mul_const (U c)).mul hf

/-- The derivative rule for an actual product of three resolvents. -/
theorem hasDerivAt_triple (G : Fin 3 → ℝ → A) (Ba Bb U : A) (x : ℝ)
    (hG : ∀ s, HasDerivAt (G s) (G s x*U*G s x) x) :
    HasDerivAt (fun t => G 0 t*Ba*G 1 t*Bb*G 2 t)
      ((G 0 x*U*(G 0 x*Ba*G 1 x*Bb*G 2 x)+(G 0 x*Ba*G 1 x)*U*(G 1 x*Bb*G 2 x))+
        (G 0 x*Ba*G 1 x*Bb*G 2 x)*U*G 2 x) x := by
  have hh := ((((hG 0).mul_const Ba).mul (hG 1)).mul_const Bb).mul (hG 2)
  convert hh using 1 <;> simp only [mul_add,add_mul,mul_assoc]

end Derivatives
end ThreeResolventWord
end PolynomialWigner
