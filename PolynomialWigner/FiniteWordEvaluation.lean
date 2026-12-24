import PolynomialWigner.MinimalSchurCoordinates

/-! Finite homogeneous word expansions and evaluation of nilpotent FM realizations. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- Split a finite word into its initial letter and tail. -/
def finWordConsEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by rcases p with ⟨a, f⟩; simp

/-- Ordered word expansion of a power; commutativity is not required. -/
theorem sum_pow_eq_ordered_words {α R : Type*} [Fintype α] [Ring R]
    (A : α → R) (n : ℕ) :
    (∑ r, A r) ^ n = ∑ w : Fin n → α, wordProduct A (List.ofFn w) := by
  classical
  induction n with
  | zero => simp [wordProduct]
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    symm
    calc
      (∑ w : Fin (n + 1) → α, wordProduct A (List.ofFn w)) =
          ∑ p : α × (Fin n → α), A p.1 * wordProduct A (List.ofFn p.2) := by
        apply Fintype.sum_equiv (finWordConsEquiv α n)
        intro w
        have he : w = Fin.cons (w 0) (fun j => w j.succ) := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        conv_lhs => rw [he, List.ofFn_cons]
        rfl
      _ = _ := by rw [Fintype.sum_prod_type]

/-- A finite coefficient sum can be grouped by degree and indexed by finite
words; coefficient-zero words cause no additional terms. -/
theorem freeCoefficient_sum_by_length {k : ℕ} (p : NCPolynomial k)
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (F : List (Fin k) → M) :
    (∑ w ∈ (freeCoefficients p).support, freeCoefficients p w • F w) =
      ∑ n ∈ Finset.range (freeDegree p + 1),
        ∑ v : Fin n → Fin k, freeCoefficients p (List.ofFn v) • F (List.ofFn v) := by
  classical
  have hgrade (n : ℕ) :
      (∑ v : Fin n → Fin k, freeCoefficients p (List.ofFn v) • F (List.ofFn v)) =
        ∑ w ∈ (freeCoefficients p).support.filter (fun w => w.length = n),
          freeCoefficients p w • F w := by
    apply Finset.sum_bij_ne_zero (fun v _ _ => List.ofFn v)
    · intro v hv hn
      apply Finset.mem_filter.mpr
      refine ⟨Finsupp.mem_support_iff.mpr ?_, by simp⟩
      intro hz
      exact hn (by rw [hz, zero_smul])
    · intro v hv hn u hu hm he
      exact List.ofFn_injective he
    · intro w hw hn
      obtain ⟨hw, hlen⟩ := Finset.mem_filter.mp hw
      subst n
      refine ⟨w.get, Finset.mem_univ _, ?_, List.ofFn_get w⟩
      simpa using hn
    · intro v hv hn
      rfl
  have hbound (w : List (Fin k)) (hw : w ∈ (freeCoefficients p).support) :
      w.length ∈ Finset.range (freeDegree p + 1) := by
    apply Finset.mem_range.mpr
    have hh : w.length ≤ freeDegree p := Finset.le_sup (f := List.length) hw
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hbound]
  apply Finset.sum_congr rfl
  intro n hn
  exact (hgrade n).symm

/-- Homogeneous matrix evaluation indexed by words of exactly one length. -/
def homogeneousWordEvaluation {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ v : Fin n → Fin k, freeCoefficients p (List.ofFn v) • wordProduct X (List.ofFn v)

theorem evalMatrix_eq_sum_homogeneous {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalMatrix p X = ∑ n ∈ Finset.range (freeDegree p + 1), homogeneousWordEvaluation p X n := by
  rw [evalMatrix_eq_sum_coefficients]
  exact freeCoefficient_sum_by_length p (wordProduct X)

theorem homogeneousWordEvaluation_zero {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    homogeneousWordEvaluation p X 0 = freeCoefficients p [] • 1 := by
  simp [homogeneousWordEvaluation, wordProduct]

/-- Split a finite word into its prefix and final letter. -/
def finWordSnocEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun f := (fun j => f j.castSucc, f (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv p := by rcases p with ⟨f, a⟩; simp

theorem homogeneousWordEvaluation_succ {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    homogeneousWordEvaluation p X (n + 1) =
      ∑ v : Fin n → Fin k, ∑ r : Fin k,
        freeCoefficients p (List.ofFn v ++ [r]) • (wordProduct X (List.ofFn v) * X r) := by
  classical
  unfold homogeneousWordEvaluation
  trans ∑ v : (Fin n → Fin k) × Fin k,
    freeCoefficients p (List.ofFn v.1 ++ [v.2]) • (wordProduct X (List.ofFn v.1) * X v.2)
  · apply Fintype.sum_equiv (finWordSnocEquiv (Fin k) n)
    intro w
    have he : w = Fin.snoc (fun j => w j.castSucc) (w (Fin.last n)) := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    conv_lhs => rw [List.ofFn_succ' w]
    simp [finWordSnocEquiv, wordProduct, List.map_append, List.prod_append]
  · rw [Fintype.sum_prod_type]

theorem evalMatrix_eq_constant_add_homogeneous {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalMatrix p X = freeCoefficients p [] • 1 +
      ∑ n ∈ Finset.range (freeDegree p), homogeneousWordEvaluation p X (n + 1) := by
  rw [evalMatrix_eq_sum_homogeneous, Finset.sum_range_succ', homogeneousWordEvaluation_zero]
  exact add_comm _ _

/-- A harmless unit factor on the matrix index, used for row/column tensor products. -/
def unitMatrixAmplification {η : Type*} :
    Matrix η η ℂ →ₗ[ℂ] Matrix (Unit × η) (Unit × η) ℂ where
  toFun M := M.submatrix Prod.snd Prod.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem unitMatrixAmplification_apply {η : Type*} (M : Matrix η η ℂ)
    (i j : Unit × η) : unitMatrixAmplification M i j = M i.2 j.2 := rfl

@[simp] theorem unitMatrixAmplification_one {η : Type*} [DecidableEq η] :
    unitMatrixAmplification (1 : Matrix η η ℂ) = 1 := by
  ext ⟨u, i⟩ ⟨v, j⟩
  cases u
  cases v
  simp [Matrix.one_apply]

/-- A scalar matrix tensored with a physical matrix is scalar multiplication. -/
theorem unit_kronecker_eq_smul {η : Type*} (C : Matrix Unit Unit ℂ) (M : Matrix η η ℂ) :
    Matrix.kronecker C M = C () () • unitMatrixAmplification M := by
  ext ⟨u, i⟩ ⟨v, j⟩
  cases u
  cases v
  rfl

theorem kronecker_mul' {a b c u v w : Type*} [Fintype b] [Fintype v]
    (A : Matrix a b ℂ) (B : Matrix b c ℂ) (X : Matrix u v ℂ) (Y : Matrix v w ℂ) :
    Matrix.kronecker A X * Matrix.kronecker B Y = Matrix.kronecker (A * B) (X * Y) :=
  (Matrix.mul_kronecker_mul A B X Y).symm

theorem wordProduct_kronecker {α κ η : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (A : α → Matrix κ κ ℂ) (X : α → Matrix η η ℂ) (w : List α) :
    wordProduct (fun r => Matrix.kronecker (A r) (X r)) w =
      Matrix.kronecker (wordProduct A w) (wordProduct X w) := by
  induction w with
  | nil => simp [wordProduct, Matrix.one_kronecker_one]
  | cons r w ih =>
    simp only [wordProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, kronecker_mul']

/-- The homogeneous term of the matrix FM transfer expression is precisely the
homogeneous part of the given free polynomial. -/
theorem matrixFM_homogeneous {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (A : Fin k → Matrix κ κ ℂ)
    (b : Fin k → Matrix κ Unit ℂ) (c : Matrix Unit κ ℂ)
    (hc : ∀ (w : List (Fin k)) (r : Fin k),
      (c * wordProduct A w * b r) () () = freeCoefficients p (w ++ [r]))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    Matrix.kronecker c (1 : Matrix (Fin N) (Fin N) ℂ) *
      (∑ r, Matrix.kronecker (A r) (X r)) ^ n *
      (∑ r, Matrix.kronecker (b r) (X r)) =
    unitMatrixAmplification (homogeneousWordEvaluation p X (n + 1)) := by
  classical
  rw [sum_pow_eq_ordered_words, homogeneousWordEvaluation_succ]
  simp only [Matrix.mul_sum, Matrix.sum_mul, map_sum, map_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro r _
  rw [wordProduct_kronecker, kronecker_mul', kronecker_mul', Matrix.one_mul,
    unit_kronecker_eq_smul, hc]

/-- Actual matrix evaluation of a finite FM realization. The identity is
proved from its word coefficients and works for arbitrary noncommuting inputs. -/
theorem matrixFM_eval_eq {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (A : Fin k → Matrix κ κ ℂ)
    (b : Fin k → Matrix κ Unit ℂ) (c : Matrix Unit κ ℂ)
    (hc : ∀ (w : List (Fin k)) (r : Fin k),
      (c * wordProduct A w * b r) () () = freeCoefficients p (w ++ [r]))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    unitMatrixAmplification (evalMatrix p X) =
      freeCoefficients p [] • (1 : Matrix (Unit × Fin N) (Unit × Fin N) ℂ) +
      Matrix.kronecker c (1 : Matrix (Fin N) (Fin N) ℂ) *
        finiteGeometricSum (∑ r, Matrix.kronecker (A r) (X r)) (freeDegree p) *
        (∑ r, Matrix.kronecker (b r) (X r)) := by
  rw [evalMatrix_eq_constant_add_homogeneous]
  simp only [map_add, map_smul, unitMatrixAmplification_one, map_sum]
  congr 1
  let T := ∑ r, Matrix.kronecker (A r) (X r)
  have he : Matrix.kronecker c (1 : Matrix (Fin N) (Fin N) ℂ) *
      finiteGeometricSum T (freeDegree p) =
      ∑ n ∈ Finset.range (freeDegree p), Matrix.kronecker c 1 * T ^ n := by
    rw [finiteGeometricSum, Matrix.mul_sum]
  change _ = Matrix.kronecker c 1 * finiteGeometricSum T (freeDegree p) * _
  rw [he, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  exact (matrixFM_homogeneous p A b c hc X n).symm

/-- Coordinate column of a state vector. -/
def basisStateColumn {V κ : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Basis κ ℂ V) (x : V) : Matrix κ Unit ℂ := fun i _ => B.repr x i

/-- Coordinate row of an output functional. -/
def basisOutputRow {V κ : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Basis κ ℂ V) (c : V →ₗ[ℂ] ℂ) : Matrix Unit κ ℂ := fun _ i => c (B i)

theorem toMatrix_mul_basisStateColumn {V κ : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype κ] [DecidableEq κ] (B : Basis κ ℂ V) (T : Module.End ℂ V) (x : V) :
    LinearMap.toMatrix B B T * basisStateColumn B x = basisStateColumn B (T x) := by
  ext i u
  have h := congrFun (LinearMap.toMatrix_mulVec_repr B B T x) i
  exact h

theorem basisOutputRow_mul_basisStateColumn {V κ : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype κ] (B : Basis κ ℂ V) (c : V →ₗ[ℂ] ℂ) (x : V) :
    (basisOutputRow B c * basisStateColumn B x) () () = c x := by
  have h := congrArg c (B.sum_repr x)
  simpa [basisOutputRow, basisStateColumn, Matrix.mul_apply, map_sum, map_smul,
    mul_comm] using h

theorem wordProduct_toMatrix {α V κ : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype κ] [DecidableEq κ] (B : Basis κ ℂ V) (A : α → Module.End ℂ V) (w : List α) :
    wordProduct (fun r => LinearMap.toMatrix B B (A r)) w =
      LinearMap.toMatrix B B (wordProduct A w) := by
  have h := map_list_prod (LinearMap.toMatrixAlgEquiv B) (w.map A)
  simpa [wordProduct, List.map_map, Function.comp_def] using h.symm

/-- The constructed minimal FM realization evaluates to the original free
polynomial in every matrix size. -/
theorem polynomialMinimal_matrix_eval {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (B : Basis κ ℂ (PolynomialMinimalState p))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    unitMatrixAmplification (evalMatrix p X) =
      freeCoefficients p [] • (1 : Matrix (Unit × Fin N) (Unit × Fin N) ℂ) +
      Matrix.kronecker (basisOutputRow B (polynomialMinimalOutput p))
        (1 : Matrix (Fin N) (Fin N) ℂ) *
        finiteGeometricSum
          (∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (X r))
          (freeDegree p) *
        (∑ r, Matrix.kronecker (basisStateColumn B (polynomialMinimalInput p r)) (X r)) := by
  apply matrixFM_eval_eq
  intro w r
  rw [wordProduct_toMatrix, Matrix.mul_assoc, toMatrix_mul_basisStateColumn,
    basisOutputRow_mul_basisStateColumn, polynomialMinimal_coefficient]

end PolynomialWigner
