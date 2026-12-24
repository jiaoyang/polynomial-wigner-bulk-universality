import PolynomialWigner_Paper.DetFactors
import Mathlib.LinearAlgebra.Projection

/-! The two-block proof of the invariant-space step of Proposition 3.12.
Projection need not be orthogonal. The quotient is treated in the dual. -/
noncomputable section
namespace PolynomialWigner.Paper45
open scoped Matrix
set_option maxHeartbeats 1400000
variable {k d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def TrivialKernel (A : Fin k → Matrix ι ι ℂ) :=
  ∀ x : ι → ℂ, (∀ i, A i *ᵥ x = 0) → x = 0

theorem adjointNilpotent (A : Fin k → Matrix ι ι ℂ) (a : ℕ) (ha : JointlyNilpotentAt A a) :
    JointlyNilpotentAt (fun r => (A r)ᴴ) a := by
  intro w hw
  have he := congrArg Matrix.conjTranspose (ha w.reverse (by simpa))
  simpa [wordProduct, Matrix.conjTranspose_list_prod,Function.comp_def] using he

theorem zeroProjection (A T : Fin k → Matrix ι ι ℂ) (P : Matrix ι ι ℂ)
    (hk : TrivialKernel A) (hi : P * P = P) (hs : ∀ i, P * A i * P = A i * P)
    (ht : ∀ i, T i * P = A i * P) (a : ℕ) (ha : JointlyNilpotentAt T a) : P = 0 := by
  have step (m : ℕ) (x : ι → ℂ) (hx : P *ᵥ x = x)
      (h : ∀ w : List (Fin k), w.length = m → wordProduct T w *ᵥ x = 0) : x = 0 := by
    induction m generalizing x with
    | zero => simpa [wordProduct] using h [] rfl
    | succ m ih =>
      apply hk
      intro r
      have he : T r *ᵥ x = A r *ᵥ x := by
        calc
          _ = (T r * P) *ᵥ x := by rw [← Matrix.mulVec_mulVec,hx]
          _ = _ := by rw [ht,← Matrix.mulVec_mulVec,hx]
      apply ih
      · calc
          _ = (P * A r * P) *ᵥ x := by rw [← Matrix.mulVec_mulVec,hx,Matrix.mulVec_mulVec]
          _ = _ := by rw [hs,← Matrix.mulVec_mulVec,hx]
      · intro w hw
        have e : wordProduct T (w ++ [r]) = wordProduct T w * T r := by simp [wordProduct]
        rw [← he, Matrix.mulVec_mulVec, ← e]
        exact h _ (by simp [hw])
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.zero_mulVec]
  exact step a _ (by rw [Matrix.mulVec_mulVec,hi]) (fun w hw => by rw [ha w hw,Matrix.zero_mulVec])

theorem projectionDichotomy (A : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hk : TrivialKernel A) (hk' : TrivialKernel (fun i => (A i)ᴴ))
    (N : ℕ) (h : ∀ m ≥ N, Irreducible (monicDet A (genericTuple k m)))
    (P : Matrix (Fin d) (Fin d) ℂ) (hi : P * P = P) (hs : ∀ i, P * A i * P = A i * P) :
    P = 0 ∨ P = 1 := by
  let Q := 1 - P
  let B := fun i => Q * A i
  let C := fun i => P * A i
  have hsum (i) : B i + C i = A i := by
    unfold B C Q
    rw [Matrix.sub_mul,Matrix.one_mul,sub_add_cancel]
  have hz (i) : Q * A i * P = 0 := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,hs,sub_self]
  have hprod (i j) : B i * C j = 0 := by
    unfold B C
    rw [← Matrix.mul_assoc,hz,Matrix.zero_mul]
  rcases splitNilpotent A B C hsum hprod N h with ⟨a,ha⟩ | ⟨a,ha⟩
  · right
    have hQ : Q * Q = Q := by
      unfold Q
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
    have hQ' : Qᴴ * Qᴴ = Qᴴ := by rw [← Matrix.conjTranspose_mul,hQ]
    have hqa (i) : Qᴴ * (A i)ᴴ * Qᴴ = (A i)ᴴ * Qᴴ := by
      have he : Q * A i * Q = Q * A i := by
        change Q * A i * (1-P) = _
        rw [Matrix.mul_sub,Matrix.mul_one,hz,sub_zero]
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose he
    have ht (i) : (B i)ᴴ * Qᴴ = (A i)ᴴ * Qᴴ := by
      unfold B
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,hQ']
    have hzero := zeroProjection _ _ _ hk' hQ' hqa ht a (adjointNilpotent B a ha)
    have he : 1 - P = 0 := by
      simpa only [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] using
        congrArg Matrix.conjTranspose hzero
    exact (sub_eq_zero.mp he).symm
  · exact Or.inl (zeroProjection A C P hk hi hs hs a ha)

theorem noInvariantSubspace (A : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hk : TrivialKernel A) (hk' : TrivialKernel (fun i => (A i)ᴴ))
    (N : ℕ) (h : ∀ m ≥ N, Irreducible (monicDet A (genericTuple k m))) :
    TupleIrreducible (fun i => Matrix.toLin' (A i)) := by
  intro W hw
  obtain ⟨U,hu⟩ := W.exists_isCompl
  let T := W.linearProjOfIsCompl U hu
  let P := LinearMap.toMatrix' (W.subtype.comp T)
  have he (x) : P *ᵥ x = (T x : Fin d → ℂ) := by
    change Matrix.toLin' (LinearMap.toMatrix' _) x = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hmem (x) : P *ᵥ x ∈ W := by rw [he]; exact (T x).property
  have hfix (x) (hx : x ∈ W) : P *ᵥ x = x := by
    rw [he]
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hu (⟨x,hx⟩ : W))
  have hi : P * P = P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact hfix _ (hmem _)
  have hs (r) : P * A r * P = A r * P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact hfix _ (hw r _ (hmem _))
  rcases projectionDichotomy A hk hk' N h P hi hs with h0 | h1
  · left
    apply eq_bot_iff.mpr
    intro x hx
    have he' := hfix x hx
    rw [h0,Matrix.zero_mulVec] at he'
    exact he'.symm
  · right
    apply top_unique
    intro x _
    simpa only [h1,Matrix.one_mulVec] using hmem x

#print axioms noInvariantSubspace
end PolynomialWigner.Paper45
