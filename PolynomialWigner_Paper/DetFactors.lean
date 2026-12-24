import PolynomialWigner_Paper.Determinants
import PolynomialWigner_Paper.AllSizeNilpotence

/-! Passing from irreducibility at large generic sizes to joint nilpotence of
one of two factors. Rectangular padding is justified by Sylvester's identity. -/
noncomputable section
namespace PolynomialWigner.Paper45
open scoped Matrix
set_option maxHeartbeats 1200000
variable {k d n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem padding (A : Fin k → Matrix ι ι ℂ) (h : n ≤ m)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    ∃ Y : Fin k → Matrix (Fin m) (Fin m) ℂ, monicDet A Y = monicDet A X := by
  let E : Matrix (Fin m) (Fin n) ℂ := fun i j => if i = Fin.castLE h j then 1 else 0
  have he : Eᵀ * E = 1 := by
    ext i j
    simp [E,Matrix.mul_apply,ite_mul,Matrix.one_apply,eq_comm]
  refine ⟨fun r => E * X r * Eᵀ, ?_⟩
  let U := Matrix.kronecker (1 : Matrix ι ι ℂ) E
  let V := ∑ r, Matrix.kronecker (A r) (X r * Eᵀ)
  have huv : U * V = ∑ r, Matrix.kronecker (A r) (E * X r * Eᵀ) := by
    simp only [U,V,Matrix.mul_sum,Matrix.kronecker,← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_assoc]
  have hvu : V * U = ∑ r, Matrix.kronecker (A r) (X r) := by
    simp only [U,V,Matrix.sum_mul,Matrix.kronecker,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,Matrix.mul_assoc,he]
  rw [monicDet_complex, monicDet_complex, ← huv, ← hvu, Matrix.det_one_sub_mul_comm]

theorem specializeMonicDet (A : Fin k → Matrix ι ι ℂ) (X : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.eval (fun a : Fin k × Fin n × Fin n => X a.1 a.2.1 a.2.2)
      (monicDet A (genericTuple k n)) = monicDet A X := by
  let f := MvPolynomial.eval (fun a : Fin k × Fin n × Fin n => X a.1 a.2.1 a.2.2)
  let T := Matrix.compRingEquiv ι (Fin n) (EntryRing k n)
  change f (T _).det = _
  rw [RingHom.map_det, map_sub, map_one, map_sum, map_sub, map_one, map_sum, monicDet_complex]
  congr 2
  apply Finset.sum_congr rfl
  intro r _
  ext ⟨i,a⟩ ⟨j,b⟩
  change f (A r i j • MvPolynomial.X (r,a,b)) = A r i j * X r a b
  simp [f, Algebra.smul_def, MvPolynomial.algebraMap_eq]

theorem unitTest (A : Fin k → Matrix ι ι ℂ) (h : n ≤ m)
    (hu : IsUnit (monicDet A (genericTuple k m))) (X : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    (1 - ∑ r, Matrix.kronecker (A r) (X r)).det ≠ 0 := by
  obtain ⟨Y,hy⟩ := padding A h X
  rw [← monicDet_complex, ← hy, ← specializeMonicDet]
  exact (hu.map _).ne_zero

theorem nilpotentFactor (B C : Fin k → Matrix (Fin d) (Fin d) ℂ) (N : ℕ)
    (h : ∀ m ≥ N, IsUnit (monicDet B (genericTuple k m)) ∨
      IsUnit (monicDet C (genericTuple k m))) :
    (∃ a, JointlyNilpotentAt B a) ∨ (∃ a, JointlyNilpotentAt C a) := by
  by_cases hb : ∀ n, ∃ m ≥ n, IsUnit (monicDet B (genericTuple k m))
  · left
    apply allSizeNilpotence
    intro n X
    obtain ⟨m,hm,hu⟩ := hb n
    exact unitTest B hm hu X
  · push_neg at hb
    obtain ⟨a,ha⟩ := hb
    right
    apply allSizeNilpotence
    intro n X
    let m := max N (max n a)
    have h₁ : N ≤ m := le_max_left _ _
    have h₂ : n ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have h₃ : a ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    exact unitTest C h₂ ((h m h₁).resolve_left (ha m h₃)) X

#print axioms nilpotentFactor

/-- Splitting the coefficients. The vanishing of Bᵢ Cⱼ is the invariant-space condition. -/
theorem splitDet {R : Type*} [CommRing R] [Algebra ℂ R]
    (A B C : Fin k → Matrix ι ι ℂ) (hs : ∀ i, B i + C i = A i)
    (hz : ∀ i j, B i * C j = 0) (X : Fin k → Matrix (Fin n) (Fin n) R) :
    monicDet A X = monicDet B X * monicDet C X := by
  let T := fun D : Fin k → Matrix ι ι ℂ => ∑ r, matrixScalarTensor (D r) (X r)
  have hadd : T B + T C = T A := by
    unfold T
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← hs]
    ext i j
    simp [add_smul]
  have hzero : T B * T C = 0 := by
    unfold T
    simp only [Matrix.sum_mul,Matrix.mul_sum,matrixScalarTensor_mul,hz,matrixScalarTensor_zero,
      Finset.sum_const_zero]
  change flatDet (1 - T A) = flatDet (1 - T B) * flatDet (1 - T C)
  rw [← flatDet_mul, Matrix.sub_mul, Matrix.mul_sub (T B), Matrix.mul_one,
    Matrix.one_mul, hzero, sub_zero, ← hadd, add_comm (T B), sub_add_eq_sub_sub]

/-- The precise eventual irreducibility input of Theorem 3.11(b). -/
def EventualGenericAtoms (k : ℕ) : Prop :=
  ∀ f : NCPolynomial k, Irreducible f → constantTerm f = 1 →
    ∃ N : ℕ, ∀ n ≥ N, Irreducible (genericDet f n)

theorem splitNilpotent (A B C : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hs : ∀ i, B i + C i = A i) (hz : ∀ i j, B i * C j = 0) (N : ℕ)
    (h : ∀ m ≥ N, Irreducible (monicDet A (genericTuple k m))) :
    (∃ a, JointlyNilpotentAt B a) ∨ (∃ a, JointlyNilpotentAt C a) := by
  apply nilpotentFactor B C N
  intro m hm
  exact (h m hm).isUnit_or_isUnit (splitDet A B C hs hz (genericTuple k m))

#print axioms splitNilpotent
end PolynomialWigner.Paper45
