import PolynomialWigner_Paper.Levels
import PolynomialWigner.ReciprocalInvariantSubspaces
import PolynomialWigner.ShiftedReciprocalIrreducibility

/-! Determinantal representation of a normalized free atom. The polynomial
is arbitrary, including non-Hermitian atoms. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Module
open scoped Matrix
set_option maxHeartbeats 1800000
variable {k : ℕ} {ι n R : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [CommRing R] [IsDomain R]

omit [IsDomain R] in
theorem flatSylvester (B : Matrix ι Unit (Matrix n n R)) (C : Matrix Unit ι (Matrix n n R)) :
    flatDet (1 + B * C) = (1 + (C * B) () ()).det := by
  rw [flatDet,map_add,map_one,Matrix.compRingEquiv_apply,flattenMul,Matrix.det_one_add_mul_comm,
    ← flattenMul]
  have he : 1 + Matrix.comp Unit Unit n n R (C * B) =
      ((1 + (C * B) () ()).submatrix (Equiv.punitProd n : Unit × n ≃ n)
        (Equiv.punitProd n : Unit × n ≃ n)) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    cases i
    cases j
    simp [Matrix.one_apply]
  rw [he, Matrix.det_submatrix_equiv_self]

theorem feedbackElimination (N : Matrix ι ι (Matrix n n R))
    (B : Matrix ι Unit (Matrix n n R)) (C : Matrix Unit ι (Matrix n n R))
    (a : ℕ) (ha : N ^ a = 0) :
    flatDet (1 - (N - B * C)) = (1 + (C * finiteGeometricSum N a * B) () ()).det := by
  have hd : flatDet (1-N) = 1 := by
    rw [flatDet,map_sub,map_one]
    exact det_one_sub_nilpotent _ ((show IsNilpotent N from ⟨a,ha⟩).map (Matrix.compRingEquiv ι n R))
  have he : 1 - (N - B * C) = (1-N) * (1 + (finiteGeometricSum N a * B) * C) := by
    rw [Matrix.mul_add,Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      one_sub_mul_finiteGeometricSum, ha, sub_zero, Matrix.one_mul,sub_sub_eq_add_sub,add_sub_right_comm]
  rw [he,flatDet_mul,hd,one_mul,flatSylvester,← Matrix.mul_assoc]

variable [Algebra ℂ R] (p : NCPolynomial k) (D : Basis ι ℂ (PolynomialMinimalState p))

def reciprocalMatrices (r : Fin k) :=
  LinearMap.toMatrix D D (polynomialReciprocalTuple p r)

theorem feedbackIdentity (h₁ : constantTerm p = 1) (X : Fin k → Matrix n n R) :
    monicDet (reciprocalMatrices p D) X = (evalStarAlgebra p X).det := by
  let T := fun r => LinearMap.toMatrix D D (polynomialMinimalTuple p r)
  let b := fun r => basisStateColumn D (polynomialMinimalInput p r)
  let c := basisOutputRow D (polynomialMinimalOutput p)
  let N := ∑ r, matrixScalarTensor (T r) (X r)
  let B := ∑ r, matrixScalarTensor (b r) (X r)
  let C := matrixScalarTensor c (1 : Matrix n n R)
  have ht : JointlyNilpotentAt T (freeDegree p) := by
    intro w hw
    unfold T
    rw [wordProduct_toMatrix, polynomialMinimalTuple_jointlyNilpotent p w hw, map_zero]
  have ha : N ^ freeDegree p = 0 := matrixScalarTensor_sum_nilpotent T X _ ht
  have he : (∑ r, matrixScalarTensor (reciprocalMatrices p D r) (X r)) = N - B * C := by
    unfold N B C
    rw [Matrix.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [matrixScalarTensor_mul, mul_one, reciprocalMatrices, polynomialReciprocalTuple,
      feedbackTuple,map_sub,toMatrix_smulRight]
    ext i j
    simp [T,b,c,sub_smul]
  rw [monicDet,he,feedbackElimination _ _ _ _ ha,polynomialMinimal_algebra_eval p D,
    ← constantTerm_eq_freeCoefficients_nil, h₁,one_smul]

theorem matrixFeedbackAction (r : Fin k) (v : PolynomialMinimalState p) :
    D.equivFun (polynomialReciprocalTuple p r v) = reciprocalMatrices p D r *ᵥ D.equivFun v := by
  simpa only [reciprocalMatrices, Basis.equivFun_apply] using
    (LinearMap.toMatrix_mulVec_repr D D (polynomialReciprocalTuple p r) v).symm

theorem feedbackIrreducible (h₁ : constantTerm p = 1) (hp : Irreducible p) :
    TupleIrreducible (fun i => Matrix.toLin' (reciprocalMatrices p D i)) := by
  have he := normalized_shift_feedback_irreducible p 0 (by simp [h₁])
    (by simpa only [map_zero,sub_zero] using hp)
  apply tupleIrreducible_of_equiv_intertwine (polynomialReciprocalTuple p) _ D.equivFun
    (matrixFeedbackAction p D)
  simpa only [polynomialReciprocalTuple,h₁,sub_zero,inv_one,one_smul] using he

theorem feedbackKernel (hn : Nonconstant p) : TrivialKernel (reciprocalMatrices p D) := by
  letI := polynomialMinimalState_nontrivial p hn
  intro x hx
  obtain ⟨v,rfl⟩ := D.equivFun.surjective x
  have hv : v = 0 := by
    apply feedback_common_kernel_eq_zero _ _ _ _ (polynomialMinimalTuple_jointlyNilpotent p)
      (polynomialMinimalTuple_reachable p) (polynomialMinimalTuple_observable p)
    intro r
    apply D.equivFun.injective
    rw [map_zero]
    exact (matrixFeedbackAction p D r v).trans (hx r)
  rw [hv,map_zero]

#print axioms feedbackIdentity
#print axioms feedbackIrreducible
#print axioms feedbackKernel

variable {d : ℕ}

theorem eventualNonunit [Nonempty (Fin d)] (A : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hk : TrivialKernel A) :
    ∃ N : ℕ, ∀ m ≥ N, ¬ IsUnit (monicDet A (genericTuple k m)) := by
  by_contra! h
  have hnil : ∃ a, JointlyNilpotentAt A a := by
    apply allSizeNilpotence
    intro n X
    obtain ⟨m,hm,hu⟩ := h n
    exact unitTest A hm hu X
  obtain ⟨a,ha⟩ := hnil
  obtain ⟨v,hv,hz⟩ := nilpotentMatrixKernel A a ha
  exact hv (hk v hz)

theorem atomNonconstant (hp : Irreducible p) : Nonconstant p :=
  nonconstantOfAtom 0 (by simpa only [map_zero,sub_zero] using hp)

theorem determinantRepresentation (h₁ : constantTerm p = 1) (hp : Irreducible p) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Fin k → Matrix (Fin d) (Fin d) ℂ,
      TupleIrreducible (fun i => Matrix.toLin' (A i)) ∧ TrivialKernel A ∧
      ∀ m, genericDet p m = monicDet A (genericTuple k m) := by
  have hn := atomNonconstant p hp
  letI := polynomialMinimalState_nontrivial p hn
  let D := Module.finBasis ℂ (PolynomialMinimalState p)
  refine ⟨_, Module.finrank_pos, reciprocalMatrices p D, feedbackIrreducible p D h₁ hp,
    feedbackKernel p D hn, fun m => (feedbackIdentity p D h₁ _).symm⟩

theorem eventualAtomNonunit (h₁ : constantTerm p = 1) (hp : Irreducible p) :
    ∃ N : ℕ, ∀ m ≥ N, ¬ IsUnit (genericDet p m) := by
  obtain ⟨d,hd,A,_,hk,he⟩ := determinantRepresentation p h₁ hp
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  simp_rw [he]
  exact eventualNonunit A hk

/-- Remaining geometric step for 3.11(b). This definition makes no assertion
about the value of the threshold. -/
def PencilFactorProperty (k : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ A : Fin k → Matrix (Fin d) (Fin d) ℂ,
    TupleIrreducible (fun i => Matrix.toLin' (A i)) → TrivialKernel A →
    ∃ N : ℕ, ∀ m ≥ N, ∀ g h : EntryRing k m, monicDet A (genericTuple k m) = g * h →
      IsUnit g ∨ IsUnit h

theorem atoms_of_factor_property (h : PencilFactorProperty k) : EventualGenericAtoms k := by
  intro f hf h₁
  obtain ⟨d,hd,A,hi,hk,he⟩ := determinantRepresentation f h₁ hf
  obtain ⟨N,hN⟩ := h d hd A hi hk
  obtain ⟨M,hM⟩ := eventualAtomNonunit f h₁ hf
  refine ⟨max N M,fun m hm => ⟨hM m (le_trans (le_max_right _ _) hm),?_⟩⟩
  intro a b hab
  rw [he] at hab
  exact hN m (le_trans (le_max_left _ _) hm) a b hab

#print axioms determinantRepresentation
#print axioms eventualAtomNonunit
#print axioms atoms_of_factor_property
end PolynomialWigner.Paper45
