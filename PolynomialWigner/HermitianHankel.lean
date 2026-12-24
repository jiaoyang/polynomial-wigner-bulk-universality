import PolynomialWigner.MinimalPolynomialLinearization
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Hermitian form of a minimal symmetric descriptor

A reachable descriptor with conjugate-reversal coefficients supplies a
canonical Hermitian form. Observability makes it nondegenerate. In particular,
the form is constructed from the coefficients, rather than supplied as an
extra realization hypothesis.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- Synthesis of a state from a finite linear combination of input words. -/
def descriptorSynthesis (A : ι → Module.End ℂ V) (b : V) :
    (List ι →₀ ℂ) →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ (fun w => wordProduct A w b)

theorem descriptor_word_span_eq_top (A : ι → Module.End ℂ V) (b : V)
    (hr : DescriptorReachable A b) :
    Submodule.span ℂ (Set.range (fun w => wordProduct A w b)) = ⊤ := by
  apply hr
  · intro r x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      apply Submodule.subset_span
      exact ⟨r :: w, by simp [wordProduct, Module.End.mul_apply]⟩
    | zero => simp
    | add x y hx hy ihx ihy => simpa using Submodule.add_mem _ ihx ihy
    | smul a x hx ih => simpa using Submodule.smul_mem _ a ih
  · apply Submodule.subset_span
    exact ⟨[], by simp [wordProduct]⟩

theorem descriptorSynthesis_surjective (A : ι → Module.End ℂ V) (b : V)
    (hr : DescriptorReachable A b) : Function.Surjective (descriptorSynthesis A b) := by
  apply LinearMap.range_eq_top.mp
  rw [descriptorSynthesis, Finsupp.range_linearCombination,
    descriptor_word_span_eq_top A b hr]

/-- A chosen finite word presentation; all ensuing identities are independent
of this choice. -/
def descriptorPresentation (A : ι → Module.End ℂ V) (b : V)
    (hr : DescriptorReachable A b) (x : V) : List ι →₀ ℂ :=
  Classical.choose (descriptorSynthesis_surjective A b hr x)

@[simp] theorem descriptorPresentation_spec (A : ι → Module.End ℂ V) (b : V)
    (hr : DescriptorReachable A b) (x : V) :
    descriptorSynthesis A b (descriptorPresentation A b hr x) = x :=
  Classical.choose_spec (descriptorSynthesis_surjective A b hr x)

/-- The coefficient pairing with a finite word presentation in its first slot. -/
def wordHankelPair (A : ι → Module.End ℂ V) (c : V →ₗ[ℂ] ℂ)
    (s : List ι →₀ ℂ) (y : V) : ℂ :=
  s.sum (fun w z => star z * c (wordProduct A w.reverse y))

theorem wordHankelPair_add_right (A : ι → Module.End ℂ V) (c : V →ₗ[ℂ] ℂ)
    (s : List ι →₀ ℂ) (x y : V) :
    wordHankelPair A c s (x + y) = wordHankelPair A c s x + wordHankelPair A c s y := by
  simp [wordHankelPair, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem wordHankelPair_smul_right (A : ι → Module.End ℂ V) (c : V →ₗ[ℂ] ℂ)
    (s : List ι →₀ ℂ) (a : ℂ) (x : V) :
    wordHankelPair A c s (a • x) = a * wordHankelPair A c s x := by
  simp [wordHankelPair, Finsupp.sum, Finset.mul_sum, mul_left_comm]

/-- Conjugate-reversal symmetry of the coefficients is precisely Hermitian
symmetry of the word Hankel pairing. -/
theorem wordHankelPair_symmetry (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (s t : List ι →₀ ℂ) :
    wordHankelPair A c s (descriptorSynthesis A b t) =
      star (wordHankelPair A c t (descriptorSynthesis A b s)) := by
  classical
  have hsym (w v : List ι) :
      c (wordProduct A w.reverse (wordProduct A v b)) =
        star (c (wordProduct A v.reverse (wordProduct A w b))) := by
    simpa [wordProduct, List.map_append, List.prod_append, Module.End.mul_apply,
      List.reverse_append] using hc (w.reverse ++ v)
  simp only [wordHankelPair, descriptorSynthesis, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_smul, smul_eq_mul, star_sum, star_mul, star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  rw [hsym]
  ring

/-- The actual form on states, obtained from any finite word presentation. -/
def descriptorHankelForm (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b) (x y : V) : ℂ :=
  wordHankelPair A c (descriptorPresentation A b hr x) y

theorem descriptorHankelForm_hermitian (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (x y : V) :
    descriptorHankelForm A b c hr x y = star (descriptorHankelForm A b c hr y x) := by
  have h := wordHankelPair_symmetry A b c hc
    (descriptorPresentation A b hr x) (descriptorPresentation A b hr y)
  simpa [descriptorHankelForm] using h

/-- The form is independent of the chosen word presentation. -/
theorem descriptorHankelForm_synthesis (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (s : List ι →₀ ℂ) (y : V) :
    descriptorHankelForm A b c hr (descriptorSynthesis A b s) y =
      wordHankelPair A c s y := by
  rw [descriptorHankelForm_hermitian A b c hr hc]
  have h := wordHankelPair_symmetry A b c hc s (descriptorPresentation A b hr y)
  simpa [descriptorHankelForm] using h.symm

theorem descriptorHankelForm_add_right (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b) (x y z : V) :
    descriptorHankelForm A b c hr x (y + z) =
      descriptorHankelForm A b c hr x y + descriptorHankelForm A b c hr x z :=
  wordHankelPair_add_right _ _ _ _ _

theorem descriptorHankelForm_smul_right (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b) (a : ℂ) (x y : V) :
    descriptorHankelForm A b c hr x (a • y) =
      a * descriptorHankelForm A b c hr x y :=
  wordHankelPair_smul_right _ _ _ _ _

theorem descriptorHankelForm_zero_right (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b) (x : V) :
    descriptorHankelForm A b c hr x 0 = 0 := by
  simp [descriptorHankelForm, wordHankelPair]

theorem descriptorHankelForm_add_left (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (x y z : V) :
    descriptorHankelForm A b c hr (x + y) z =
      descriptorHankelForm A b c hr x z + descriptorHankelForm A b c hr y z := by
  rw [descriptorHankelForm_hermitian A b c hr hc,
    descriptorHankelForm_add_right, star_add,
    ← descriptorHankelForm_hermitian A b c hr hc x z,
    ← descriptorHankelForm_hermitian A b c hr hc y z]

theorem descriptorHankelForm_smul_left (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (a : ℂ) (x y : V) :
    descriptorHankelForm A b c hr (a • x) y =
      star a * descriptorHankelForm A b c hr x y := by
  rw [descriptorHankelForm_hermitian A b c hr hc,
    descriptorHankelForm_smul_right, star_mul,
    ← descriptorHankelForm_hermitian A b c hr hc x y]
  ring

theorem descriptorHankelForm_zero_left (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b))) (y : V) :
    descriptorHankelForm A b c hr 0 y = 0 := by
  rw [descriptorHankelForm_hermitian A b c hr hc, descriptorHankelForm_zero_right]
  simp

/-- The Hankel form pairs input words with their reversed output words. -/
theorem descriptorHankelForm_word (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (w : List ι) (y : V) :
    descriptorHankelForm A b c hr (wordProduct A w b) y =
      c (wordProduct A w.reverse y) := by
  have h := descriptorHankelForm_synthesis A b c hr hc (Finsupp.single w 1) y
  simpa [descriptorSynthesis, wordHankelPair] using h

/-- The input vector represents the output functional under the form. -/
theorem descriptorHankelForm_input (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (y : V) : descriptorHankelForm A b c hr b y = c y := by
  simpa [wordProduct] using descriptorHankelForm_word A b c hr hc [] y

/-- Every state operator is self-adjoint with respect to the constructed form. -/
theorem descriptorHankelForm_intertwines (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (r : ι) (x y : V) :
    descriptorHankelForm A b c hr (A r x) y = descriptorHankelForm A b c hr x (A r y) := by
  have hx : x ∈ Submodule.span ℂ (Set.range (fun w => wordProduct A w b)) := by
    rw [descriptor_word_span_eq_top A b hr]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    have hw : A r (wordProduct A w b) = wordProduct A (r :: w) b := by
      simp [wordProduct, Module.End.mul_apply]
    rw [hw, descriptorHankelForm_word A b c hr hc, descriptorHankelForm_word A b c hr hc]
    simp [wordProduct, List.reverse_cons, List.map_append, List.prod_append, Module.End.mul_apply]
  | zero => simp [descriptorHankelForm_zero_left A b c hr hc]
  | add x z hx hz ihx ihz =>
    rw [map_add, descriptorHankelForm_add_left A b c hr hc,
      descriptorHankelForm_add_left A b c hr hc, ihx, ihz]
  | smul a x hx ih =>
    rw [map_smul, descriptorHankelForm_smul_left A b c hr hc,
      descriptorHankelForm_smul_left A b c hr hc, ih]

/-- Observability proves nondegeneracy of the form; no positivity is asserted. -/
theorem descriptorHankelForm_nondegenerate (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b) (ho : Observable A c)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (y : V) (hy : ∀ x, descriptorHankelForm A b c hr x y = 0) : y = 0 := by
  apply observable_eq_zero_of_word_outputs A c ho
  intro w
  have h := hy (wordProduct A w.reverse b)
  rw [descriptorHankelForm_word A b c hr hc] at h
  simpa using h

theorem descriptorHankelForm_sum_right {κ : Type*}
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (s : Finset κ) (f : κ → V) (x : V) :
    descriptorHankelForm A b c hr x (∑ i ∈ s, f i) =
      ∑ i ∈ s, descriptorHankelForm A b c hr x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [descriptorHankelForm_zero_right]
  | @insert i s hi ih => simp [Finset.sum_insert hi, descriptorHankelForm_add_right, ih]

theorem descriptorHankelForm_sum_left {κ : Type*}
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (s : Finset κ) (f : κ → V) (x : V) :
    descriptorHankelForm A b c hr (∑ i ∈ s, f i) x =
      ∑ i ∈ s, descriptorHankelForm A b c hr (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [descriptorHankelForm_zero_left A b c hr hc]
  | @insert i s hi ih =>
    simp [Finset.sum_insert hi, descriptorHankelForm_add_left A b c hr hc, ih]

theorem descriptorHankelForm_basis_right {κ : Type*} [Fintype κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (B : Basis κ ℂ V) (x y : V) :
    descriptorHankelForm A b c hr x y =
      ∑ j, (B.repr y j) * descriptorHankelForm A b c hr x (B j) := by
  conv_lhs => rw [← B.sum_repr y]
  rw [descriptorHankelForm_sum_right]
  simp only [descriptorHankelForm_smul_right]

theorem descriptorHankelForm_basis_left {κ : Type*} [Fintype κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ V) (x y : V) :
    descriptorHankelForm A b c hr x y =
      ∑ j, star (B.repr x j) * descriptorHankelForm A b c hr (B j) y := by
  conv_lhs => rw [← B.sum_repr x]
  rw [descriptorHankelForm_sum_left A b c hr hc]
  simp only [descriptorHankelForm_smul_left A b c hr hc]

/-- The Gram matrix of the constructed form in an arbitrary finite basis. -/
def descriptorHankelMatrix {κ : Type*} (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b) (B : Basis κ ℂ V) : Matrix κ κ ℂ :=
  fun i j => descriptorHankelForm A b c hr (B i) (B j)

theorem descriptorHankelMatrix_hermitian {κ : Type*}
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ V) :
    (descriptorHankelMatrix A b c hr B).conjTranspose = descriptorHankelMatrix A b c hr B := by
  ext i j
  exact (descriptorHankelForm_hermitian A b c hr hc (B i) (B j)).symm

/-- The intertwining identity becomes `A* H = H A` in coordinates. -/
theorem descriptorHankelMatrix_intertwines {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ V) (r : ι) :
    (LinearMap.toMatrix B B (A r)).conjTranspose * descriptorHankelMatrix A b c hr B =
      descriptorHankelMatrix A b c hr B * LinearMap.toMatrix B B (A r) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
    descriptorHankelMatrix]
  rw [← descriptorHankelForm_basis_left A b c hr hc B]
  rw [descriptorHankelForm_intertwines A b c hr hc]
  rw [descriptorHankelForm_basis_right A b c hr B]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Both the constant metric and every metric-weighted pencil coefficient are
Hermitian. -/
theorem descriptorHankelMatrix_coefficient_hermitian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ V) (r : ι) :
    (descriptorHankelMatrix A b c hr B * LinearMap.toMatrix B B (A r)).conjTranspose =
      descriptorHankelMatrix A b c hr B * LinearMap.toMatrix B B (A r) := by
  rw [Matrix.conjTranspose_mul, descriptorHankelMatrix_hermitian A b c hr hc,
    descriptorHankelMatrix_intertwines A b c hr hc]

/-- Observability implies that the Gram matrix is invertible. -/
theorem descriptorHankelMatrix_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (ho : Observable A c)
    (hc : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ V) : (descriptorHankelMatrix A b c hr B).det ≠ 0 := by
  intro hz
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let y : V := B.equivFun.symm v
  have hyrepr (j : κ) : B.repr y j = v j := by
    change B.equivFun (B.equivFun.symm v) j = v j
    rw [LinearEquiv.apply_symm_apply]
  have hy (i : κ) : descriptorHankelForm A b c hr (B i) y = 0 := by
    rw [descriptorHankelForm_basis_right A b c hr B]
    have he := congrFun hMv i
    simp only [Matrix.mulVec, dotProduct, descriptorHankelMatrix, Pi.zero_apply] at he
    simpa only [hyrepr, mul_comm] using he
  have hyzero : y = 0 := by
    apply descriptorHankelForm_nondegenerate A b c hr ho hc
    intro x
    rw [descriptorHankelForm_basis_left A b c hr hc B]
    simp [hy]
  apply hv
  funext i
  rw [← hyrepr, hyzero, map_zero]
  rfl

end PolynomialWigner
