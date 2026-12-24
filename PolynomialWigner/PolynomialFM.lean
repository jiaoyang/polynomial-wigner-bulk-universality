import PolynomialWigner.Model
import PolynomialWigner.MinimalPolynomialLinearization
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Induction

/-!
# Canonical finite FM realizations of free polynomials

Words up to the degree of the polynomial index a finite state space. Truncated
right shifts construct the FM coefficient representation directly. Applying the
proved reachable/observable quotient then produces a genuinely minimal jointly
nilpotent realization, rather than assuming one exists.
-/
noncomputable section
open scoped BigOperators

namespace PolynomialWigner

/-- The finite word coefficient function of a free polynomial. -/
def freeCoefficients {k : ℕ} (p : NCPolynomial k) : List (Fin k) →₀ ℂ :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid p

def freeDegree {k : ℕ} (p : NCPolynomial k) : ℕ :=
  (freeCoefficients p).support.sup List.length

theorem freeCoefficients_eq_zero_of_degree_lt {k : ℕ} (p : NCPolynomial k)
    (w : List (Fin k)) (hw : freeDegree p < w.length) : freeCoefficients p w = 0 := by
  by_contra hn
  have hle : w.length ≤ freeDegree p := Finset.le_sup (Finsupp.mem_support_iff.mpr hn)
  omega

/-- Words of bounded length over the finite input alphabet. -/
def TruncatedWord (k d : ℕ) := {w : List (Fin k) // w.length ≤ d}

instance truncatedWord_finite (k d : ℕ) : Finite (TruncatedWord k d) := by
  let encode : TruncatedWord k d → (n : Fin (d + 1)) × (Fin n.val → Fin k) :=
    fun w => ⟨⟨w.val.length, Nat.lt_succ_of_le w.property⟩, w.val.get⟩
  apply Finite.of_injective encode
  intro v w hvw
  apply Subtype.ext
  have h := congrArg (fun x : (n : Fin (d + 1)) × (Fin n.val → Fin k) => List.ofFn x.2) hvw
  simpa [encode, List.ofFn_get] using h

instance truncatedWord_fintype (k d : ℕ) : Fintype (TruncatedWord k d) := Fintype.ofFinite _
instance truncatedWord_decidableEq (k d : ℕ) : DecidableEq (TruncatedWord k d) := Classical.decEq _

/-- The right shift kills words that would exceed the truncation degree. -/
def truncatedRightShift (k d : ℕ) (r : Fin k) :
    Module.End ℂ (TruncatedWord k d → ℂ) where
  toFun f w := if h : (w.val ++ [r]).length ≤ d then f ⟨w.val ++ [r], h⟩ else 0
  map_add' := by
    intro f g
    funext w
    simp only [Pi.add_apply]
    split_ifs <;> simp only [Pi.add_apply, add_zero]
  map_smul' := by
    intro a f
    funext w
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> first | rfl | simp only [Pi.smul_apply, smul_eq_mul, mul_zero]

/-- A tuple word acts by appending that word to the coefficient coordinate. -/
theorem truncatedRightShift_word_apply (k d : ℕ) (w : List (Fin k))
    (f : TruncatedWord k d → ℂ) (v : TruncatedWord k d) :
    wordProduct (truncatedRightShift k d) w f v =
      if h : (v.val ++ w).length ≤ d then f ⟨v.val ++ w, h⟩ else 0 := by
  induction w generalizing v with
  | nil => simp [wordProduct, v.property]
  | cons r w ih =>
    simp only [wordProduct, List.map_cons, List.prod_cons, Module.End.mul_apply]
    change (if h : (v.val ++ [r]).length ≤ d then
      wordProduct (truncatedRightShift k d) w f ⟨v.val ++ [r], h⟩ else 0) = _
    split_ifs with hvr hwhole hwhole
    · rw [ih]
      have h : ((v.val ++ [r]) ++ w).length ≤ d := by
        simpa [List.append_assoc] using hwhole
      simp only [dif_pos h]
      congr 1
      apply Subtype.ext
      simp [List.append_assoc]
    · rw [ih]
      have h : ¬ ((v.val ++ [r]) ++ w).length ≤ d := by
        simpa [List.append_assoc] using hwhole
      simp only [dif_neg h]
    · have hlen := v.property
      simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hvr hwhole
      omega
    · rfl

/-- The canonical shift tuple is jointly nilpotent, without any realization assumption. -/
theorem truncatedRightShift_jointlyNilpotent (k d : ℕ) :
    JointlyNilpotentAt (truncatedRightShift k d) (d + 1) := by
  intro w hw
  apply LinearMap.ext
  intro f
  funext v
  rw [truncatedRightShift_word_apply]
  have hh : ¬ (v.val ++ w).length ≤ d := by simp only [List.length_append, hw]; omega
  simp only [dif_neg hh, LinearMap.zero_apply, Pi.zero_apply]

/-- The coefficient vector of the input polynomial. -/
def polynomialCoefficientState {k : ℕ} (p : NCPolynomial k) :
    TruncatedWord k (freeDegree p) → ℂ := fun w => freeCoefficients p w.val

def polynomialFMInput {k : ℕ} (p : NCPolynomial k) (r : Fin k) :
    TruncatedWord k (freeDegree p) → ℂ :=
  truncatedRightShift k (freeDegree p) r (polynomialCoefficientState p)

def polynomialFMOutput {k : ℕ} (p : NCPolynomial k) :
    (TruncatedWord k (freeDegree p) → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj ⟨[], Nat.zero_le _⟩

/-- The canonical FM coefficients are exactly the nonconstant coefficients of
`p`, with the last letter carried by the input vector. -/
theorem polynomialFM_coefficient {k : ℕ} (p : NCPolynomial k)
    (w : List (Fin k)) (r : Fin k) :
    polynomialFMOutput p
      (wordProduct (truncatedRightShift k (freeDegree p)) w (polynomialFMInput p r)) =
      freeCoefficients p (w ++ [r]) := by
  change wordProduct (truncatedRightShift k (freeDegree p)) w
    (truncatedRightShift k (freeDegree p) r (polynomialCoefficientState p))
      ⟨[], Nat.zero_le _⟩ = _
  have he : wordProduct (truncatedRightShift k (freeDegree p)) w
      (truncatedRightShift k (freeDegree p) r (polynomialCoefficientState p)) =
      wordProduct (truncatedRightShift k (freeDegree p)) (w ++ [r])
        (polynomialCoefficientState p) := by
    simp [wordProduct, List.map_append, List.prod_append, Module.End.mul_apply]
  rw [he, truncatedRightShift_word_apply]
  simp only [List.nil_append]
  split_ifs with h
  · rfl
  · exact (freeCoefficients_eq_zero_of_degree_lt p _ (Nat.lt_of_not_ge h)).symm

@[simp] theorem freeCoefficients_algebraMap {k : ℕ} (c : ℂ) :
    freeCoefficients (algebraMap ℂ (NCPolynomial k) c) = Finsupp.single [] c := by
  change FreeAlgebra.equivMonoidAlgebraFreeMonoid (algebraMap ℂ (NCPolynomial k) c) = _
  rw [AlgEquiv.commutes]
  rfl

/-- A nonconstant free polynomial has a nonzero FM coefficient. -/
theorem exists_nonzero_polynomialFM_coefficient {k : ℕ} (p : NCPolynomial k)
    (hp : Nonconstant p) :
    ∃ (w : List (Fin k)) (r : Fin k), freeCoefficients p (w ++ [r]) ≠ 0 := by
  by_contra h
  push_neg at h
  apply hp (freeCoefficients p [])
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  change freeCoefficients p = freeCoefficients (algebraMap ℂ (NCPolynomial k) (freeCoefficients p []))
  rw [freeCoefficients_algebraMap]
  ext w
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w r _ => simp [h w r]

/-- The genuinely minimal state space canonically constructed from the free polynomial. -/
abbrev PolynomialMinimalState {k : ℕ} (p : NCPolynomial k) :=
  MinimalState (truncatedRightShift k (freeDegree p)) (polynomialFMInput p) (polynomialFMOutput p)

def polynomialMinimalTuple {k : ℕ} (p : NCPolynomial k) :
    Fin k → Module.End ℂ (PolynomialMinimalState p) :=
  minimalTuple (truncatedRightShift k (freeDegree p)) (polynomialFMInput p) (polynomialFMOutput p)

def polynomialMinimalInput {k : ℕ} (p : NCPolynomial k) :
    Fin k → PolynomialMinimalState p :=
  minimalInput (truncatedRightShift k (freeDegree p)) (polynomialFMInput p) (polynomialFMOutput p)

def polynomialMinimalOutput {k : ℕ} (p : NCPolynomial k) :
    PolynomialMinimalState p →ₗ[ℂ] ℂ :=
  minimalOutput (truncatedRightShift k (freeDegree p)) (polynomialFMInput p) (polynomialFMOutput p)

instance polynomialMinimalState_finiteDimensional {k : ℕ} (p : NCPolynomial k) :
    FiniteDimensional ℂ (PolynomialMinimalState p) := inferInstance

theorem polynomialMinimalTuple_reachable {k : ℕ} (p : NCPolynomial k) :
    Reachable (polynomialMinimalTuple p) (polynomialMinimalInput p) := minimalTuple_reachable _ _ _

theorem polynomialMinimalTuple_observable {k : ℕ} (p : NCPolynomial k) :
    Observable (polynomialMinimalTuple p) (polynomialMinimalOutput p) := minimalTuple_observable _ _ _

theorem polynomialMinimal_coefficient {k : ℕ} (p : NCPolynomial k)
    (w : List (Fin k)) (r : Fin k) :
    polynomialMinimalOutput p (wordProduct (polynomialMinimalTuple p) w (polynomialMinimalInput p r)) =
      freeCoefficients p (w ++ [r]) := by
  rw [polynomialMinimalOutput, polynomialMinimalTuple, polynomialMinimalInput,
    minimal_word_coefficient, polynomialFM_coefficient]

/-- Joint nilpotency of the minimal FM tuple follows from the actual free
polynomial's finite coefficient support. -/
theorem polynomialMinimalTuple_jointlyNilpotent {k : ℕ} (p : NCPolynomial k) :
    JointlyNilpotentAt (polynomialMinimalTuple p) (freeDegree p) := by
  apply minimalTuple_jointlyNilpotent_of_coefficients
  intro w hw r
  rw [polynomialFM_coefficient]
  apply freeCoefficients_eq_zero_of_degree_lt
  simp only [List.length_append, List.length_singleton]
  omega

theorem polynomialMinimalState_nontrivial {k : ℕ} (p : NCPolynomial k)
    (hp : Nonconstant p) : Nontrivial (PolynomialMinimalState p) := by
  obtain ⟨w, r, hr⟩ := exists_nonzero_polynomialFM_coefficient p hp
  apply minimalState_nontrivial_of_coefficient _ _ _ w r
  rw [polynomialFM_coefficient]
  exact hr

/-- Lemma 2.7's constant-one-normalized reciprocal descriptor is obtained from a
nonconstant free polynomial; no FM realization, minimality, or nilpotency is supplied. -/
theorem polynomial_reciprocal_descriptor {k : ℕ} (p : NCPolynomial k)
    (hp : Nonconstant p) :
    ∃ b₀ : PolynomialMinimalState p,
      (∀ r, feedbackTuple (polynomialMinimalTuple p) (polynomialMinimalInput p)
        (polynomialMinimalOutput p) r b₀ = polynomialMinimalInput p r) ∧
      (-polynomialMinimalOutput p) b₀ = 1 ∧
      DescriptorReachable (feedbackTuple (polynomialMinimalTuple p) (polynomialMinimalInput p)
        (polynomialMinimalOutput p)) b₀ ∧
      Observable (feedbackTuple (polynomialMinimalTuple p) (polynomialMinimalInput p)
        (polynomialMinimalOutput p)) (-polynomialMinimalOutput p) := by
  letI := polynomialMinimalState_nontrivial p hp
  exact reciprocal_descriptor_minimality _ (freeDegree p)
    (polynomialMinimalTuple_jointlyNilpotent p) _ _
    (polynomialMinimalTuple_reachable p) (polynomialMinimalTuple_observable p)

/-- A word monomial is the ordered product of its free generators. -/
def freeWordMonomial {k : ℕ} (w : List (Fin k)) : NCPolynomial k :=
  (w.map (FreeAlgebra.ι ℂ)).prod

theorem freeCoefficients_symm_single {k : ℕ} (w : List (Fin k)) (c : ℂ) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Fin k)).symm
      (Finsupp.single w c) = c • freeWordMonomial w := by
  change (MonoidAlgebra.lift ℂ (FreeMonoid (Fin k)) (NCPolynomial k)
    (FreeMonoid.lift (FreeAlgebra.ι ℂ))) (Finsupp.single w c) = _
  rw [MonoidAlgebra.lift_single, FreeMonoid.lift_apply]
  rfl

/-- The finite coefficient expansion reconstructs the original free polynomial. -/
theorem freePolynomial_eq_sum_coefficients {k : ℕ} (p : NCPolynomial k) :
    p = ∑ w ∈ (freeCoefficients p).support, freeCoefficients p w • freeWordMonomial w := by
  have h := congrArg (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Fin k)).symm
    (Finsupp.sum_single (freeCoefficients p))
  simp only [Finsupp.sum, map_sum] at h
  calc
    p = (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Fin k)).symm
        (freeCoefficients p) := (AlgEquiv.symm_apply_apply _ p).symm
    _ = ∑ w ∈ (freeCoefficients p).support,
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Fin k)).symm
          (Finsupp.single w (freeCoefficients p w)) := h.symm
    _ = _ := Finset.sum_congr rfl (fun w _ => freeCoefficients_symm_single w _)

/-- Evaluation of a word is its ordered matrix product. -/
theorem evalMatrix_freeWordMonomial {k N : ℕ} (w : List (Fin k))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalMatrix (freeWordMonomial w) X = (w.map X).prod := by
  simp [evalMatrix, freeWordMonomial, map_list_prod, List.map_map, Function.comp_def]

/-- The finite word-coefficient expansion also holds at every matrix substitution. -/
theorem evalMatrix_eq_sum_coefficients {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalMatrix p X = ∑ w ∈ (freeCoefficients p).support,
      freeCoefficients p w • (w.map X).prod := by
  conv_lhs => rw [freePolynomial_eq_sum_coefficients p]
  simp only [evalMatrix, map_sum, map_smul]
  congr 1
  funext w
  rw [← evalMatrix_freeWordMonomial]
  rfl

end PolynomialWigner
