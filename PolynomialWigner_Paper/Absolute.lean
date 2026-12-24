import PolynomialWigner.Irreducibility
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Absolute irreducibility via descent of an invariant projection.
This is independent of the determinant argument. -/
noncomputable section
namespace PolynomialWigner.Paper45
open scoped Matrix
open MvPolynomial
set_option maxHeartbeats 1300000
variable {k d : ℕ} {K : Type*} [Field K]

def SimpleTuple (A : Fin k → Matrix (Fin d) (Fin d) K) :=
  TupleIrreducible (fun r => Matrix.toLin' (A r))

theorem projectionCriterion (A : Fin k → Matrix (Fin d) (Fin d) K) :
    SimpleTuple A ↔ ∀ P : Matrix (Fin d) (Fin d) K, P * P = P →
      (∀ r, P * A r * P = A r * P) → P = 0 ∨ P = 1 := by
  constructor
  · intro hi P hP hA
    let W := LinearMap.range (Matrix.toLin' P)
    have hm (x) : P *ᵥ x ∈ W := ⟨x,rfl⟩
    have hf (x) (hx : x ∈ W) : P *ᵥ x = x := by
      obtain ⟨v,rfl⟩ := hx
      change P *ᵥ P *ᵥ v = P *ᵥ v
      rw [Matrix.mulVec_mulVec,hP]
    have hw : TupleInvariant (fun r => Matrix.toLin' (A r)) W := by
      intro r x hx
      obtain ⟨y,rfl⟩ := hx
      refine ⟨A r *ᵥ P *ᵥ y,?_⟩
      change P *ᵥ A r *ᵥ P *ᵥ y = A r *ᵥ P *ᵥ y
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hA,Matrix.mulVec_mulVec]
    rcases hi W hw with h0 | h1
    · left
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [Matrix.zero_mulVec]
      have hz := hm (Pi.single i 1)
      rw [h0,Submodule.mem_bot] at hz
      exact hz
    · right
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [Matrix.one_mulVec]
      exact hf _ (by rw [h1]; trivial)
  · intro hi W hw
    obtain ⟨U,hu⟩ := W.exists_isCompl
    let T := W.linearProjOfIsCompl U hu
    let P := LinearMap.toMatrix' (W.subtype.comp T)
    have he (x) : P *ᵥ x = (T x : Fin d → K) := by
      change Matrix.toLin' (LinearMap.toMatrix' _) x = _
      rw [Matrix.toLin'_toMatrix']
      rfl
    have hmem (x) : P *ᵥ x ∈ W := by rw [he]; exact (T x).property
    have hfix (x) (hx : x ∈ W) : P *ᵥ x = x := by
      rw [he]
      exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hu (⟨x,hx⟩ : W))
    have hid : P * P = P := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [← Matrix.mulVec_mulVec]
      exact hfix _ (hmem _)
    have hs (r) : P * A r * P = A r * P := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      exact hfix _ (hw r _ (hmem _))
    rcases hi P hid hs with h0 | h1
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

variable [Algebra ℂ K]

theorem specializeAvoid {σ : Type*} [Finite σ] (f : MvPolynomial σ ℂ →ₐ[ℂ] K)
    (g : MvPolynomial σ ℂ) (hg : f g ≠ 0) :
    ∃ φ : MvPolynomial σ ℂ →+* ℂ, (∀ z, φ (C z) = z) ∧ φ g ≠ 0 ∧
      ∀ a b, f a = f b → φ a = φ b := by
  let I := RingHom.ker f
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have hn : g ∉ vanishingIdeal (zeroLocus I) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact hg
  rw [mem_vanishingIdeal_iff] at hn
  push_neg at hn
  obtain ⟨x,hx,hg'⟩ := hn
  refine ⟨eval x,fun z => eval_C z, hg',fun a b he => ?_⟩
  have hs := hx (a-b) (show f (a-b) = 0 by rw [map_sub,he,sub_self])
  rwa [map_sub,sub_eq_zero] at hs

theorem absoluteIrreducible (A : Fin k → Matrix (Fin d) (Fin d) ℂ) (hi : SimpleTuple A) :
    SimpleTuple (fun r => (A r).map (algebraMap ℂ K)) := by
  apply (projectionCriterion _).mpr
  intro P hP hA
  by_contra! h
  obtain ⟨h0,h1⟩ := h
  obtain ⟨i,j,hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! hh
    exact h0 (Matrix.ext hh)
  obtain ⟨a,b,hab⟩ : ∃ a b, (P - 1) a b ≠ 0 := by
    by_contra! hh
    exact h1 (sub_eq_zero.mp (Matrix.ext hh))
  let R := MvPolynomial (Fin d × Fin d) ℂ
  let f : R →ₐ[ℂ] K := aeval fun x => P x.1 x.2
  let M : Matrix (Fin d) (Fin d) R := fun i j => X (i,j)
  let T : Fin k → Matrix (Fin d) (Fin d) R := fun r => (A r).map C
  have hf : f.toRingHom.mapMatrix M = P := by
    ext i j
    change f (X (i,j)) = _
    exact MvPolynomial.aeval_X _ _
  have ht (r) : f.toRingHom.mapMatrix (T r) = (A r).map (algebraMap ℂ K) := by
    ext i j
    change f (C (A r i j)) = _
    exact f.commutes _
  have hne : f (M i j * (M-1) a b) ≠ 0 := by
    rw [map_mul]
    change (f.toRingHom.mapMatrix M) i j * (f.toRingHom.mapMatrix (M-1)) a b ≠ 0
    rw [map_sub,map_one,hf]
    exact mul_ne_zero hij hab
  obtain ⟨φ,hφ,hg,hdesc⟩ := specializeAvoid f _ hne
  have descend (U V : Matrix (Fin d) (Fin d) R)
      (h : f.toRingHom.mapMatrix U = f.toRingHom.mapMatrix V) :
      φ.mapMatrix U = φ.mapMatrix V :=
    Matrix.ext fun x y => hdesc _ _ (congrArg (fun D => D x y) h)
  have ht' (r) : φ.mapMatrix (T r) = A r := Matrix.ext fun x y => hφ _
  have hid : φ.mapMatrix M * φ.mapMatrix M = φ.mapMatrix M := by
    rw [← map_mul]
    apply descend
    rw [map_mul,hf,hP]
  have hstable (r) : φ.mapMatrix M * A r * φ.mapMatrix M = A r * φ.mapMatrix M := by
    rw [← ht',← map_mul,← map_mul,← map_mul]
    apply descend
    rw [map_mul,map_mul,map_mul,hf,ht]
    exact hA r
  rw [map_mul] at hg
  change (φ.mapMatrix M) i j * (φ.mapMatrix (M-1)) a b ≠ 0 at hg
  rw [map_sub,map_one] at hg
  rcases (projectionCriterion A).mp hi _ hid hstable with h | h <;> simp [h] at hg

#print axioms absoluteIrreducible
end PolynomialWigner.Paper45
