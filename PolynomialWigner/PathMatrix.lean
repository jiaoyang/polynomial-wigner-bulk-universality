import PolynomialWigner.PolynomialFM

/-! Finite Hermitian path matrices separate words of a prescribed degree. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- A product of `m` upper-Hessenberg matrices cannot travel more than `m`
positions to the right. -/
theorem matrixWord_zero_of_far {k N : ℕ}
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r i j, i.val + 1 < j.val → X r i j = 0)
    (w : List (Fin k)) (i j : Fin N) (h : i.val + w.length < j.val) :
    (w.map X).prod i j = 0 := by
  induction w generalizing i j with
  | nil =>
    have hij : i ≠ j := by intro he; subst j; simp at h
    simp [hij]
  | cons r w ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : i.val + 1 < a.val
    · rw [hX r i a ha, zero_mul]
    · have hw : a.val + w.length < j.val := by simp only [List.length_cons] at h; omega
      rw [ih a j hw, mul_zero]

/-- Ordered multiplication of the successive forward edge weights. -/
def forwardWordWeight {k : ℕ} (a : Fin k → ℕ → ℂ) : ℕ → List (Fin k) → ℂ
  | _, [] => 1
  | i, r :: w => a r i * forwardWordWeight a (i + 1) w

/-- At the maximum possible displacement there is precisely one path. -/
theorem matrixWord_max_displacement {k N : ℕ}
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (a : Fin k → ℕ → ℂ)
    (hX : ∀ r i j, i.val + 1 < j.val → X r i j = 0)
    (ha : ∀ r (i j : Fin N), i.val + 1 = j.val → X r i j = a r i.val)
    (w : List (Fin k)) (i j : Fin N) (h : i.val + w.length = j.val) :
    (w.map X).prod i j = forwardWordWeight a i.val w := by
  induction w generalizing i j with
  | nil =>
    have hij : i = j := Fin.ext (by simpa using h)
    subst j
    simp [forwardWordWeight]
  | cons r w ih =>
    have hb : i.val + 1 < N := by simp only [List.length_cons] at h; omega
    let b : Fin N := ⟨i.val + 1, hb⟩
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, forwardWordWeight]
    rw [Finset.sum_eq_single b]
    · rw [ha r i b rfl, ih b j (by simp only [List.length_cons] at h; dsimp [b]; omega)]
    · intro c _ hcb
      by_cases hc : i.val + 1 < c.val
      · rw [hX r i c hc, zero_mul]
      · have hne : c.val ≠ i.val + 1 := by
          intro he
          apply hcb
          apply Fin.ext
          exact he
        have hfar : c.val + w.length < j.val := by
          simp only [List.length_cons] at h
          omega
        rw [matrixWord_zero_of_far X hX w c j hfar, mul_zero]
    · simp

/-- The forward edge at position `i` is present exactly for its word label. -/
def wordEdgeWeight {k : ℕ} (w : List (Fin k)) (r : Fin k) (i : ℕ) : ℂ :=
  if w[i]? = some r then 1 else 0

/-- The upper adjacency matrix of a path whose edges are labelled by `w`. -/
def wordPathUpper {k : ℕ} (w : List (Fin k)) (r : Fin k) :
    Matrix (Fin (w.length + 1)) (Fin (w.length + 1)) ℂ :=
  fun i j => if i.val + 1 = j.val then wordEdgeWeight w r i.val else 0

/-- A real symmetric, and hence Hermitian, labelled path adjacency matrix. -/
def wordPathMatrix {k : ℕ} (w : List (Fin k)) (r : Fin k) :
    Matrix (Fin (w.length + 1)) (Fin (w.length + 1)) ℂ :=
  wordPathUpper w r + (wordPathUpper w r).conjTranspose

theorem wordPathMatrix_hermitian {k : ℕ} (w : List (Fin k)) (r : Fin k) :
    (wordPathMatrix w r).conjTranspose = wordPathMatrix w r := by
  simp [wordPathMatrix, add_comm]

theorem wordPathMatrix_zero_of_far {k : ℕ} (w : List (Fin k))
    (r : Fin k) (i j : Fin (w.length + 1)) (h : i.val + 1 < j.val) :
    wordPathMatrix w r i j = 0 := by
  have h₁ : i.val + 1 ≠ j.val := by omega
  have h₂ : j.val + 1 ≠ i.val := by omega
  simp [wordPathMatrix, wordPathUpper, Matrix.conjTranspose_apply, h₁, h₂]

theorem wordPathMatrix_forward {k : ℕ} (w : List (Fin k))
    (r : Fin k) (i j : Fin (w.length + 1)) (h : i.val + 1 = j.val) :
    wordPathMatrix w r i j = wordEdgeWeight w r i.val := by
  have h₂ : j.val + 1 ≠ i.val := by omega
  simp [wordPathMatrix, wordPathUpper, Matrix.conjTranspose_apply, h, h₂]

theorem forwardWordWeight_cons_shift {k : ℕ} (r : Fin k)
    (w v : List (Fin k)) (i : ℕ) :
    forwardWordWeight (wordEdgeWeight (r :: w)) (i + 1) v =
      forwardWordWeight (wordEdgeWeight w) i v := by
  induction v generalizing i with
  | nil => rfl
  | cons s v ih =>
    simp only [forwardWordWeight, wordEdgeWeight, List.getElem?_cons_succ, ih]

theorem forwardWordWeight_eq_indicator {k : ℕ} (w v : List (Fin k))
    (h : v.length = w.length) :
    forwardWordWeight (wordEdgeWeight w) 0 v = if v = w then 1 else 0 := by
  induction w generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero.mp (by simpa using h)
    subst v
    simp [forwardWordWeight]
  | cons r w ih =>
    cases v with
    | nil => simp at h
    | cons s v =>
      have hv : v.length = w.length := by simpa using h
      rw [forwardWordWeight, forwardWordWeight_cons_shift, ih v hv]
      simp only [wordEdgeWeight, List.getElem?_cons_zero, Option.some.injEq,
        List.cons.injEq]
      by_cases hs : r = s
      · subst s; simp
      · have hsr : s ≠ r := Ne.symm hs
        simp [hs, hsr]

/-- The endpoint entry isolates exactly the prescribed word among words of the
same length. This includes the empty word and the one-vertex path. -/
theorem wordPathMatrix_extract {k : ℕ} (w v : List (Fin k))
    (h : v.length = w.length) :
    (v.map (wordPathMatrix w)).prod 0 (Fin.last w.length) =
      if v = w then 1 else 0 := by
  rw [matrixWord_max_displacement (wordPathMatrix w) (wordEdgeWeight w)
    (wordPathMatrix_zero_of_far w) (wordPathMatrix_forward w) v 0 (Fin.last w.length)
    (by simpa using h)]
  exact forwardWordWeight_eq_indicator w v h

end PolynomialWigner
