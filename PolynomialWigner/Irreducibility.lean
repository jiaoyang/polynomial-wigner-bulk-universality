import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Invariant-subspace transfer for the normalized pencil

This file proves the first paragraph of Proposition 2.10, including the
finite-dimensional step after equation (2.41). All maps act on an actual
finite-dimensional vector space. Invertibility of `M` and `K` is represented
by linear equivalences, so their inverses have their usual mathematical meaning.

The positivity and one-dimensional fixed-space conclusions of Proposition 2.10
are not claimed in this file.
-/

noncomputable section

namespace PolynomialWigner

open scoped BigOperators

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [Fintype ι]

/-- A subspace invariant under every member of an operator tuple. -/
def TupleInvariant (A : ι → Module.End 𝕜 V) (W : Submodule 𝕜 V) : Prop :=
  ∀ i, ∀ x ∈ W, A i x ∈ W

/-- Irreducibility over the scalar field: only zero and the whole space are invariant. -/
def TupleIrreducible (A : ι → Module.End 𝕜 V) : Prop :=
  ∀ W : Submodule 𝕜 V, TupleInvariant A W → W = ⊥ ∨ W = ⊤

/-- The boundary Dyson identity (2.41), written pointwise:
`K = M⁻¹ + ∑ i, Rᵢ M Rᵢ`. -/
def DysonPencilIdentity (M K : V ≃ₗ[𝕜] V) (R : ι → Module.End 𝕜 V) : Prop :=
  ∀ x : V, K x = M.symm x + ∑ i, R i (M (R i x))

/-- The subspace inclusion in (2.41): `K W ⊆ M⁻¹ W`, expressed as
`M (K x) ∈ W` for each `x ∈ W`. No dimension assumption is needed here. -/
theorem dyson_preserves_subspace
    (M K : V ≃ₗ[𝕜] V) (R : ι → Module.End 𝕜 V)
    (hDyson : DysonPencilIdentity M K R) (W : Submodule 𝕜 V)
    (hW : TupleInvariant (fun i => M.toLinearMap.comp (R i)) W) :
    ∀ x ∈ W, M (K x) ∈ W := by
  intro x hx
  rw [hDyson x, map_add, map_sum, M.apply_symm_apply]
  apply W.add_mem hx
  apply W.sum_mem
  intro i hi
  exact hW i (M (R i x)) (hW i x hx)

/-- The full finite-dimensional invariant-subspace transfer in Proposition 2.10.
Invariance under `M Rᵢ` implies invariance under `K⁻¹ Rᵢ`. -/
theorem invariant_normalized_pencil_of_invariant_dyson_tuple
    [FiniteDimensional 𝕜 V]
    (M K : V ≃ₗ[𝕜] V) (R : ι → Module.End 𝕜 V)
    (hDyson : DysonPencilIdentity M K R) (W : Submodule 𝕜 V)
    (hW : TupleInvariant (fun i => M.toLinearMap.comp (R i)) W) :
    TupleInvariant (fun i => K.symm.toLinearMap.comp (R i)) W := by
  let F : Module.End 𝕜 V := M.toLinearMap.comp K.toLinearMap
  have hF : ∀ x ∈ W, F x ∈ W := dyson_preserves_subspace M K R hDyson W hW
  have hInj : Set.InjOn F W := by
    intro x hx y hy hxy
    exact K.injective (M.injective hxy)
  have hSurj : Set.SurjOn F W W := (LinearMap.injOn_iff_surjOn hF).mp hInj
  intro i x hx
  obtain ⟨y, hy, hEq⟩ := hSurj (hW i x hx)
  have hKy : K y = R i x := M.injective hEq
  change K.symm (R i x) ∈ W
  rw [← hKy, K.symm_apply_apply]
  exact hy

/-- Therefore irreducibility of `K⁻¹ Rᵢ` implies irreducibility of `M Rᵢ`.
This is the normalized-pencil argument preceding (2.42). -/
theorem irreducible_dyson_tuple_of_irreducible_normalized_pencil
    [FiniteDimensional 𝕜 V]
    (M K : V ≃ₗ[𝕜] V) (R : ι → Module.End 𝕜 V)
    (hDyson : DysonPencilIdentity M K R)
    (hIrred : TupleIrreducible (fun i => K.symm.toLinearMap.comp (R i))) :
    TupleIrreducible (fun i => M.toLinearMap.comp (R i)) := by
  intro W hW
  exact hIrred W
    (invariant_normalized_pencil_of_invariant_dyson_tuple M K R hDyson W hW)

end PolynomialWigner
