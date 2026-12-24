import PolynomialWigner.DysonIFT
import Mathlib.RingTheory.Unramified.Field
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Algebraicity from a nonsingular polynomial system

This module proves the finite-dimensional algebraic Jacobian criterion, including
its Kähler-differential argument. Applying it to analytic Dyson germs additionally
requires construction of the field of germs and identification of its generators.
-/
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace PolynomialWigner
set_option maxHeartbeats 1000000

section PolynomialSystem
variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] [Fintype ι] [DecidableEq ι]

/-- The algebraic chain rule, for any base-field derivation. -/
theorem derivation_aeval_mvPolynomial (D : Derivation K F F) (x : ι → F)
    (p : MvPolynomial ι K) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul,
      pderiv_mul, map_add, pderiv_X, Pi.single_apply]
    simp only [apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero,
      add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- A nonsingular square Jacobian forces every base-field derivation to vanish
on every coordinate of a solution. -/
theorem polynomial_system_derivations_vanish
    (p : ι → MvPolynomial ι K) (x : ι → F)
    (hEquation : ∀ i, aeval x (p i) = 0)
    (hJacobian : Matrix.det (fun i j => aeval x (pderiv j (p i))) ≠ 0)
    (D : Derivation K F F) : ∀ i, D (x i) = 0 := by
  let J : Matrix ι ι F := fun i j => aeval x (pderiv j (p i))
  have hVec : J.mulVec (fun i => D (x i)) = 0 := by
    funext i
    change (∑ j, aeval x (pderiv j (p i)) * D (x j)) = 0
    rw [← derivation_aeval_mvPolynomial, hEquation i, map_zero]
  have hInv := congrArg (fun v => J⁻¹.mulVec v) hVec
  dsimp only at hInv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J
    (isUnit_iff_ne_zero.mpr hJacobian), Matrix.one_mulVec, Matrix.mulVec_zero] at hInv
  exact fun i => congrFun hInv i

omit [Fintype ι] [DecidableEq ι] in
/-- Vanishing on field generators propagates to the entire generated field,
including inverses, rather than only to the polynomial subalgebra. -/
theorem derivation_eq_zero_of_field_generators (x : ι → F)
    (hGen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (D : Derivation K F F) (hx : ∀ i, D (x i) = 0) : D = 0 := by
  ext y
  have hy : y ∈ IntermediateField.adjoin K (Set.range x) := by rw [hGen]; trivial
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
  | algebraMap y => exact D.map_algebraMap y
  | add a b ha hb hDa hDb => simp [map_add, hDa, hDb]
  | inv a ha hDa => simp [D.leibniz_inv, hDa]
  | mul a b ha hb hDa hDb => simp [D.leibniz, hDa, hDb]

omit [DecidableEq ι] in
/-- Finitely many field generators give essential finite type. -/
theorem essFiniteType_of_finite_field_generators (x : ι → F)
    (hGen : IntermediateField.adjoin K (Set.range x) = ⊤) : Algebra.EssFiniteType K F := by
  classical
  rw [Algebra.essFiniteType_iff]
  let s : Finset F := Finset.univ.image x
  have hs : (s : Set F) = Set.range x := by ext y; simp [s]
  refine ⟨s, ?_⟩
  intro y
  have hy : y ∈ IntermediateField.adjoin K (Set.range x) := by rw [hGen]; trivial
  obtain ⟨a, ha, b, hb, heq⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  by_cases hzero : b = 0
  · have hyzero : y = 0 := by simp [hzero] at heq; exact heq
    refine ⟨1, one_mem _, isUnit_one, ?_⟩
    simpa only [hyzero, zero_mul] using (zero_mem (Algebra.adjoin K (s : Set F)))
  · refine ⟨b, by simpa only [hs] using hb, isUnit_iff_ne_zero.mpr hzero, ?_⟩
    rw [heq, div_mul_cancel₀ a hzero, hs]
    exact ha

omit [DecidableEq ι] in
/-- A finitely generated field with no nonzero base-field derivations is a
finite extension. The universal differential is proved zero by separation by
dual vectors, then the formal-unramifiedness criterion applies. -/
theorem finite_field_of_derivations_vanish (x : ι → F)
    (hGen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hD : ∀ D : Derivation K F F, D = 0) : Module.Finite K F := by
  have hUniversal : ∀ y, KaehlerDifferential.D K F y = 0 := by
    intro y
    apply (Module.forall_dual_apply_eq_zero_iff F _).mp
    intro φ
    have ht := Derivation.congr_fun (hD (φ.compDer (KaehlerDifferential.D K F))) y
    exact ht
  have hSub : Subsingleton (KaehlerDifferential K F) := by
    apply (subsingleton_iff_forall_eq 0).mpr
    intro v
    have hv : v ∈ Submodule.span F (Set.range (KaehlerDifferential.D K F)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    have hSpan : Submodule.span F (Set.range (KaehlerDifferential.D K F)) = ⊥ := by
      apply Submodule.span_eq_bot.mpr
      rintro _ ⟨y, rfl⟩
      exact hUniversal y
    rw [hSpan] at hv
    exact hv
  letI : Algebra.FormallyUnramified K F := ⟨hSub⟩
  letI : Algebra.EssFiniteType K F := essFiniteType_of_finite_field_generators x hGen
  exact Algebra.FormallyUnramified.finite_of_free K F

/-- A square nonsingular polynomial system defines a finite algebraic extension
at a solution generating the field. This is the algebraic step behind the
Jacobian argument in Proposition 2.5, not an assumed algebraic relation. -/
theorem polynomial_system_finite_of_nonsingular
    (p : ι → MvPolynomial ι K) (x : ι → F)
    (hEquation : ∀ i, aeval x (p i) = 0)
    (hJacobian : Matrix.det (fun i j => aeval x (pderiv j (p i))) ≠ 0)
    (hGen : IntermediateField.adjoin K (Set.range x) = ⊤) : Module.Finite K F := by
  apply finite_field_of_derivations_vanish x hGen
  intro D
  exact derivation_eq_zero_of_field_generators x hGen D
    (polynomial_system_derivations_vanish p x hEquation hJacobian D)

end PolynomialSystem
section DysonField
variable {K F n ι : Type*} [Field K] [Field F] [Algebra K F]
  [Fintype n] [DecidableEq n] [Fintype ι]

omit [DecidableEq n] in
/-- Entrywise differentiation of a product of matrices over a field. -/
theorem derivation_matrix_mul (D : Derivation K F F) (A B : Matrix n n F) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, D.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The variance map with coefficients in a base field, evaluated in an extension. -/
def fieldVariance (Kr : ι → Matrix n n K) (R : Matrix n n F) : Matrix n n F :=
  ∑ r, (Kr r).map (algebraMap K F) * R * (Kr r).map (algebraMap K F)

omit [Fintype n] [DecidableEq n] in
/-- Constants in the base field have zero matrix derivative. -/
theorem derivation_matrix_constants (D : Derivation K F F) (A : Matrix n n K) :
    (A.map (algebraMap K F)).map D = 0 := by
  ext i j
  exact D.map_algebraMap (A i j)

omit [DecidableEq n] in
/-- The variance map commutes with any derivation over its coefficient field. -/
theorem derivation_fieldVariance (D : Derivation K F F) (Kr : ι → Matrix n n K)
    (M : Matrix n n F) :
    (fieldVariance Kr M).map D = fieldVariance Kr (M.map D) := by
  have hSum : (∑ r, (Kr r).map (algebraMap K F) * M * (Kr r).map (algebraMap K F)).map D =
      ∑ r, ((Kr r).map (algebraMap K F) * M * (Kr r).map (algebraMap K F)).map D := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
  rw [fieldVariance, hSum]
  simp only [derivation_matrix_mul, derivation_matrix_constants, zero_mul, mul_zero,
    zero_add, add_zero, fieldVariance]

/-- Differentiating the Dyson equation over its coefficient field gives a vector
in the same-sign stability kernel. -/
theorem derivation_dyson_stability_kernel
    (A : Matrix n n K) (Kr : ι → Matrix n n K) (M : Matrix n n F)
    (hDyson : (A.map (algebraMap K F) - fieldVariance Kr M) * M = 1)
    (D : Derivation K F F) :
    M.map D - M * fieldVariance Kr (M.map D) * M = 0 := by
  have hDiff := congrArg (fun T : Matrix n n F => T.map D) hDyson
  have hSub : (A.map (algebraMap K F) - fieldVariance Kr M).map D =
      -fieldVariance Kr (M.map D) := by
    ext i j
    simpa only [Matrix.map_apply, Matrix.sub_apply, map_sub, D.map_algebraMap, zero_sub]
      using congrArg (fun T : Matrix n n F => -(T i j)) (derivation_fieldVariance D Kr M)
  have hOne : (1 : Matrix n n F).map D = 0 := by
    ext i j
    simp [Matrix.map_apply, Matrix.one_apply, apply_ite, D.map_one_eq_zero]
  dsimp only at hDiff
  rw [derivation_matrix_mul, hSub, hOne] at hDiff
  have hLeft : M * (A.map (algebraMap K F) - fieldVariance Kr M) = 1 :=
    Matrix.mul_eq_one_comm.mp hDyson
  have hMult := congrArg (fun T => M * T) hDiff
  dsimp only at hMult
  rw [mul_add, ← mul_assoc M (A.map (algebraMap K F) - fieldVariance Kr M), hLeft,
    one_mul, mul_zero] at hMult
  calc
    M.map D - M * fieldVariance Kr (M.map D) * M =
      M * (-fieldVariance Kr (M.map D) * M) + M.map D := by noncomm_ring
    _ = 0 := hMult

/-- Actual algebraicity of a stable matrix Dyson solution in a field generated
by its entries. Its hypotheses are the Dyson equation and injective stability,
not a presumed univariate polynomial relation for any entry. -/
theorem matrix_dyson_finite_field_extension
    (A : Matrix n n K) (Kr : ι → Matrix n n K) (M : Matrix n n F)
    (hDyson : (A.map (algebraMap K F) - fieldVariance Kr M) * M = 1)
    (hStable : Function.Injective (fun R : Matrix n n F => R - M * fieldVariance Kr R * M))
    (hGen : IntermediateField.adjoin K (Set.range (fun ij : n × n => M ij.1 ij.2)) = ⊤) :
    Module.Finite K F := by
  apply finite_field_of_derivations_vanish (fun ij : n × n => M ij.1 ij.2) hGen
  intro D
  apply derivation_eq_zero_of_field_generators (fun ij : n × n => M ij.1 ij.2) hGen D
  have hZero : M.map D = 0 := by
    apply hStable
    dsimp only
    rw [derivation_dyson_stability_kernel A Kr M hDyson D]
    simp [fieldVariance]
  intro ij
  exact congrArg (fun T : Matrix n n F => T ij.1 ij.2) hZero

/-- Each entry satisfies a nonzero univariate polynomial over the coefficient
field; existence of that polynomial is a conclusion. -/
theorem matrix_dyson_entries_isAlgebraic
    (A : Matrix n n K) (Kr : ι → Matrix n n K) (M : Matrix n n F)
    (hDyson : (A.map (algebraMap K F) - fieldVariance Kr M) * M = 1)
    (hStable : Function.Injective (fun R : Matrix n n F => R - M * fieldVariance Kr R * M))
    (hGen : IntermediateField.adjoin K (Set.range (fun ij : n × n => M ij.1 ij.2)) = ⊤) :
    ∀ i j, IsAlgebraic K (M i j) := by
  letI := matrix_dyson_finite_field_extension A Kr M hDyson hStable hGen
  exact fun i j => IsAlgebraic.of_finite K (M i j)

/-- Base change commutes with the variance map. -/
theorem map_fieldVariance {F' : Type*} [Field F'] [Algebra K F']
    (f : F →ₐ[K] F') (Kr : ι → Matrix n n K) (M : Matrix n n F) :
    f.mapMatrix (fieldVariance Kr M) = fieldVariance Kr (f.mapMatrix M) := by
  have hCoeff : ∀ A : Matrix n n K,
      f.mapMatrix (A.map (algebraMap K F)) = A.map (algebraMap K F') := by
    intro A
    ext i j
    exact f.commutes (A i j)
  simp only [fieldVariance, map_sum, map_mul, hCoeff]

/-- Nonsingular stability alone forces every matrix entry to be algebraic over
the coefficient field. No finite-generation hypothesis on the ambient field is
needed: the proof passes to the field generated by the finitely many entries. -/
theorem matrix_dyson_entries_isAlgebraic_of_stability
    (A : Matrix n n K) (Kr : ι → Matrix n n K) (M : Matrix n n F)
    (hDyson : (A.map (algebraMap K F) - fieldVariance Kr M) * M = 1)
    (hStable : Function.Injective (fun R : Matrix n n F => R - M * fieldVariance Kr R * M)) :
    ∀ i j, IsAlgebraic K (M i j) := by
  let L := IntermediateField.adjoin K (Set.range (fun ij : n × n => M ij.1 ij.2))
  let N : Matrix n n L := fun i j => ⟨M i j,
    IntermediateField.subset_adjoin K _ ⟨(i, j), rfl⟩⟩
  let emb : Matrix n n L →ₐ[K] Matrix n n F := L.val.mapMatrix
  have hEmb : Function.Injective emb := by
    intro R S h
    ext i j
    exact congrArg (fun T : Matrix n n F => T i j) h
  have hN : emb N = M := rfl
  have hCoeff : ∀ B : Matrix n n K, emb (B.map (algebraMap K L)) =
      B.map (algebraMap K F) := by
    intro B
    ext i j
    exact L.val.commutes (B i j)
  have hVar : ∀ R : Matrix n n L, emb (fieldVariance Kr R) = fieldVariance Kr (emb R) :=
    map_fieldVariance L.val Kr
  have hDysonN : (A.map (algebraMap K L) - fieldVariance Kr N) * N = 1 := by
    apply hEmb
    simpa only [map_mul, map_sub, map_one, hCoeff, hVar, hN] using hDyson
  have hStableN : Function.Injective (fun R : Matrix n n L =>
      R - N * fieldVariance Kr R * N) := by
    intro R S hRS
    apply hEmb
    apply hStable
    simpa only [map_sub, map_mul, hN, hVar] using congrArg emb hRS
  have hGenN : IntermediateField.adjoin K (Set.range (fun ij : n × n => N ij.1 ij.2)) = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    change L = IntermediateField.lift (⊤ : IntermediateField K L)
    exact (IntermediateField.lift_top K L).symm
  have hAlg := matrix_dyson_entries_isAlgebraic A Kr N hDysonN hStableN hGenN
  intro i j
  exact (hAlg i j).algHom L.val

end DysonField
end PolynomialWigner
