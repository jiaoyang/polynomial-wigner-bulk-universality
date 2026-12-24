import PolynomialWigner_Paper.Incidence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank bound from the linearized polynomial kernel equation. -/
noncomputable section
namespace PolynomialWigner.Paper45.Incidence
open scoped Matrix
open Matrix Module
set_option maxHeartbeats 1600000
variable {k d n r : ℕ} {K : Type*} [Field K]

abbrev space {m : Type*} [Fintype m] (Y : Matrix (Fin d) m K) :=
  LinearMap.range Y.mulVecLin

theorem action_mem (A : Fin k → Mat d d K) (Y : Mat d n K) (i : Fin k)
    (x : Fin d → K) (hx : x ∈ space Y) :
    A i *ᵥ x ∈ space (action A Y) := by
  obtain ⟨v,rfl⟩ := hx
  rw [space,Matrix.range_mulVecLin]
  change A i *ᵥ Y *ᵥ v ∈ _
  rw [Matrix.mulVec_mulVec]
  have he : space (A i * Y) ≤ Submodule.span K (Set.range (action A Y).col) := by
    rw [space,Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨(i,j),rfl⟩
  exact he ⟨v,rfl⟩

theorem space_le (A : Fin k → Mat d d K) (Y : Mat d n K) (H : Data k n K)
    (h : Y = action A Y * H) : space Y ≤ space (action A Y) := by
  rintro _ ⟨v,rfl⟩
  refine ⟨H *ᵥ v,?_⟩
  change action A Y *ᵥ H *ᵥ v = Y *ᵥ v
  rw [Matrix.mulVec_mulVec, ← h]

theorem space_strict (A : Fin k → Mat d d K) (hi : SimpleTuple A)
    (Y : Mat d n K) (hy : Y ≠ 0) (H : Data k n K) (h : Y = action A Y * H)
    (hne : space Y ≠ ⊤) : space Y < space (action A Y) := by
  refine lt_of_le_of_ne (space_le A Y H h) ?_
  intro he
  have hw : TupleInvariant (fun r => Matrix.toLin' (A r)) (space Y) := by
    intro i x hx
    exact he.symm ▸ action_mem A Y i x hx
  have hb := (hi _ hw).resolve_right hne
  apply hy
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.zero_mulVec]
  have hm : Y *ᵥ Pi.single i 1 ∈ space Y := ⟨_,rfl⟩
  rwa [hb,Submodule.mem_bot] at hm

def linearized (A : Fin k → Mat d d K) (H : Data k n K) (b : Mat d n K) :
    (Mat d n K × K) →ₗ[K] Mat d n K where
  toFun x := x.1 - action A x.1 * H - x.2 • b
  map_add' x y := by
    have ha : action A (x.1+y.1) = action A x.1 + action A y.1 := by
      ext i ⟨j,l⟩
      simp [action,Matrix.mul_add]
    simp only [Prod.fst_add,Prod.snd_add,ha,Matrix.add_mul,add_smul]
    abel
  map_smul' t x := by
    have ha : action A (t • x.1) = t • action A x.1 := by
      ext i ⟨j,l⟩
      simp [action,Matrix.mul_smul]
    simp only [Prod.smul_fst,Prod.smul_snd,ha,Matrix.smul_mul,smul_sub,smul_smul,
      RingHom.id_apply,smul_eq_mul]

def tangent (U : Mat d r K) (V : Mat r n K) :
    (Mat d r K × Mat r n K × K) →ₗ[K] (Mat d n K × K) where
  toFun x := (x.1 * V + U * x.2.1,x.2.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Matrix.add_mul,Matrix.mul_add, Prod.mk_add_mk]
    congr 1
    abel
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Matrix.smul_mul,Matrix.mul_smul,
      smul_add,RingHom.id_apply,Prod.smul_mk]

def assembleColumns (W : Submodule K (Fin d → K)) : (Fin n → W) →ₗ[K] Mat d n K where
  toFun x := fun i j => (x j).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rangeEstimate {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : Matrix (Fin d) (Fin k × Fin n) K) (L : V →ₗ[K] Mat d n K)
    (h : ∀ X : Data k n K, B * X ∈ LinearMap.range L) :
    n * finrank K (space B) ≤ finrank K V := by
  let F : (Fin n → space B) →ₗ[K] Mat d n K := assembleColumns _
  have hi : Function.Injective F := by
    intro x y hxy
    funext j
    exact Subtype.ext (funext fun i => congrArg (fun M => M i j) hxy)
  have hr : LinearMap.range F ≤ LinearMap.range L := by
    rintro _ ⟨x,rfl⟩
    choose v hv using fun j => (x j).property
    let X : Data k n K := fun i j => v j i
    have he : B * X = F x := Matrix.ext fun i j => congrFun (hv j) i
    exact he ▸ h X
  have he := (Submodule.finrank_mono hr).trans (LinearMap.finrank_range_le L)
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi_fintype] at he
  simpa using he

theorem fullRank (A : Fin k → Mat d d K) (hi : SimpleTuple A) (H : Data k n K)
    (U : Mat d r K) (V : Mat r n K) (b : Mat d n K)
    (hy : U * V ≠ 0) (h : U * V = action A (U * V) * H)
    (hr : r = finrank K (space (U * V))) (hn : d*d+1 < n)
    (hd : ∀ X : Data k n K, action A (U * V) * X ∈
      LinearMap.range ((linearized A H b).comp (tangent U V))) :
    space (U * V) = ⊤ := by
  have hl := rangeEstimate _ _ hd
  simp only [Mat,Module.finrank_prod,Module.finrank_matrix,Fintype.card_fin,
    Module.finrank_self,mul_one] at hl
  by_contra hne
  have ht := Submodule.finrank_lt_finrank_of_lt (space_strict A hi _ hy H h hne)
  rw [← hr] at ht
  have hr' : r ≤ d := by
    simpa [hr] using (space (U * V)).finrank_le
  have hh := Nat.mul_le_mul_left n ht
  have hrd := Nat.mul_le_mul_left d hr'
  nlinarith

#print axioms fullRank
end PolynomialWigner.Paper45.Incidence
