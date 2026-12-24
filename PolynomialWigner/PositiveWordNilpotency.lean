import PolynomialWigner.OperatorFM

/-! Nilpotency of positive-word combinations and their averaged geometric series. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι η R : Type*} [Ring R] [Algebra ℂ R]

/-- The span of words of length at least `n`. -/
def wordLengthSpace (A : ι → R) (n : ℕ) : Submodule ℂ R :=
  Submodule.span ℂ {x | ∃ w : List ι, n ≤ w.length ∧ x = wordProduct A w}

theorem wordProduct_mem_wordLengthSpace (A : ι → R) (n : ℕ) (w : List ι) (hn : n ≤ w.length) :
    wordProduct A w ∈ wordLengthSpace A n := Submodule.subset_span ⟨w, hn, rfl⟩

theorem wordLengthSpace_mul (A : ι → R) {m n : ℕ} {x y : R}
    (hx : x ∈ wordLengthSpace A m) (hy : y ∈ wordLengthSpace A n) :
    x * y ∈ wordLengthSpace A (m + n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      have hh := wordProduct_mem_wordLengthSpace A (m+n) (u ++ v) (by simp; omega)
      simpa [wordProduct, List.map_append, List.prod_append] using hh
    | zero => simp
    | add y z _ _ hy hz => simpa only [mul_add] using (wordLengthSpace A (m+n)).add_mem hy hz
    | smul a y _ hy => simpa only [mul_smul_comm] using (wordLengthSpace A (m+n)).smul_mem a hy
  | zero => simp
  | add x z _ _ hx hz => simpa only [add_mul] using (wordLengthSpace A (m+n)).add_mem hx hz
  | smul a x _ hx => simpa only [smul_mul_assoc] using (wordLengthSpace A (m+n)).smul_mem a hx

theorem wordProduct_eq_zero_of_length_ge (A : ι → R) (n : ℕ)
    (hn : JointlyNilpotentAt A n) (w : List ι) (hw : n ≤ w.length) : wordProduct A w = 0 := by
  have he := hn (w.take n) (by simp [List.length_take, Nat.min_eq_left hw])
  have hsplit := List.take_append_drop n w
  rw [← hsplit, wordProduct, List.map_append, List.prod_append]
  change wordProduct A (List.take n w) * wordProduct A (List.drop n w) = 0
  rw [he, zero_mul]

theorem wordLengthSpace_eq_bot (A : ι → R) (n : ℕ) (hn : JointlyNilpotentAt A n) :
    wordLengthSpace A n = ⊥ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨w, hw, rfl⟩
    exact (Submodule.mem_bot ℂ).mpr (wordProduct_eq_zero_of_length_ge A n hn w hw)
  · exact bot_le

theorem wordProduct_mem_lengthSpace (A : ι → R) (B : η → R)
    (hB : ∀ r, B r ∈ wordLengthSpace A 1) (w : List η) :
    wordProduct B w ∈ wordLengthSpace A w.length := by
  induction w with
  | nil => simpa [wordProduct] using wordProduct_mem_wordLengthSpace A 0 [] (by simp)
  | cons r w ih =>
    have hh := wordLengthSpace_mul A (hB r) ih
    simpa [wordProduct, Nat.add_comm] using hh

/-- Any family of finite linear combinations of positive words inherits the
original joint nilpotency order. -/
theorem jointlyNilpotent_positive_word_span (A : ι → R) (B : η → R) (n : ℕ)
    (hn : JointlyNilpotentAt A n) (hB : ∀ r, B r ∈ wordLengthSpace A 1) :
    JointlyNilpotentAt B n := by
  intro w hw
  have hh := wordProduct_mem_lengthSpace A B hB w
  rw [hw, wordLengthSpace_eq_bot A n hn, Submodule.mem_bot] at hh
  exact hh

section Averaging
variable {κ S : Type*} [Fintype κ] [DecidableEq κ] [Ring S] [Algebra ℂ S]

/-- Entrywise linear averaging commutes with right multiplication by scalar matrices. -/
theorem linearMap_matrixTensor_right (φ : S →ₗ[ℂ] ℂ) (M : Matrix κ κ S) (K : Matrix κ κ ℂ) :
    φ.mapMatrix (M * matrixScalarTensor K (1 : S)) = φ.mapMatrix M * K := by
  ext i j
  simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, matrixScalarTensor_apply, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm]

theorem linearMap_matrixScalarTensor (φ : S →ₗ[ℂ] ℂ) (M : Matrix κ κ ℂ) (x : S) :
    φ.mapMatrix (matrixScalarTensor M x) = φ x • M := by
  ext i j
  simp [LinearMap.mapMatrix_apply, matrixScalarTensor, mul_comm]

theorem averaged_geometric_mul_mem_positive_words [Fintype ι]
    (A : ι → Matrix κ κ ℂ) (s : ι → S) (φ : S →ₗ[ℂ] ℂ) (n : ℕ) (r : ι) :
    φ.mapMatrix (finiteGeometricSum (∑ t, matrixScalarTensor (A t) (s t)) n) * A r ∈
      wordLengthSpace A 1 := by
  rw [← linearMap_matrixTensor_right, finiteGeometricSum, Matrix.sum_mul, map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [sum_pow_eq_ordered_words, Matrix.sum_mul, map_sum]
  apply Submodule.sum_mem
  intro w hw
  rw [wordProduct_matrixScalarTensor, matrixScalarTensor_mul, mul_one, linearMap_matrixScalarTensor]
  apply Submodule.smul_mem
  have hh := wordProduct_mem_wordLengthSpace A 1 (List.ofFn w ++ [r]) (by simp)
  simpa [wordProduct, List.map_append, List.prod_append] using hh

/-- Averaging a finite geometric inverse and multiplying by one coefficient
still gives a jointly nilpotent tuple. No special distribution is assumed. -/
theorem averaged_geometric_jointlyNilpotent [Fintype ι]
    (A : ι → Matrix κ κ ℂ) (s : ι → S) (φ : S →ₗ[ℂ] ℂ) (n : ℕ)
    (hn : JointlyNilpotentAt A n) :
    JointlyNilpotentAt
      (fun r => φ.mapMatrix (finiteGeometricSum (∑ t, matrixScalarTensor (A t) (s t)) n) * A r) n :=
  jointlyNilpotent_positive_word_span A _ n hn (averaged_geometric_mul_mem_positive_words A s φ n)

/-- A zero physical row adds at most one to the auxiliary nilpotency order. -/
theorem jointlyNilpotent_lower_blocks {μ : Type*} [Fintype μ] [DecidableEq μ]
    (A : ι → Matrix κ κ ℂ) (C : ι → Matrix κ μ ℂ) (n : ℕ)
    (hn : JointlyNilpotentAt A n) :
    JointlyNilpotentAt (fun r => Matrix.fromBlocks (0 : Matrix μ μ ℂ) 0 (C r) (A r)) (n+1) := by
  have hword (w : List ι) (r : ι) :
      wordProduct (fun t => Matrix.fromBlocks (0 : Matrix μ μ ℂ) 0 (C t) (A t)) (w ++ [r]) =
        Matrix.fromBlocks 0 0 (wordProduct A w * C r) (wordProduct A w * A r) := by
    induction w with
    | nil => simp [wordProduct]
    | cons t w ih =>
      simp only [List.cons_append, wordProduct, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
      simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  intro w hw
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w r _ =>
    have hw' : w.length = n := by simpa using hw
    rw [hword, hn w hw']
    simp

/-- Joint nilpotency is preserved by a change of finite matrix indices. -/
theorem jointlyNilpotent_submatrix_equiv {μ : Type*} [Fintype μ] [DecidableEq μ]
    (A : ι → Matrix κ κ ℂ) (e : μ ≃ κ) (n : ℕ) (hn : JointlyNilpotentAt A n) :
    JointlyNilpotentAt (fun r => (A r).submatrix e e) n := by
  have he (w : List ι) : wordProduct (fun r => (A r).submatrix e e) w =
      (wordProduct A w).submatrix e e := by
    induction w with
    | nil => simp [wordProduct]
    | cons r w ih =>
      simp only [wordProduct, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih, Matrix.submatrix_mul_equiv]
  intro w hw
  rw [he, hn w hw]
  rfl

end Averaging
end PolynomialWigner
