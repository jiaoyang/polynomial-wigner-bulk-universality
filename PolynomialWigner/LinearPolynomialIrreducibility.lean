import PolynomialWigner.MinimalPencilShift
import PolynomialWigner.Regularity
import PolynomialWigner.PositiveWordNilpotency

/-! A complete irreducibility argument for free polynomials of degree at most one.
No free Bertini or free-locus theorem is needed in this case: observability of
the zero nilpotent tuple makes the output functional injective. -/
noncomputable section
namespace PolynomialWigner

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- A vector space embedded into its scalar field has only two subspaces. -/
theorem submodule_eq_bot_or_top_of_injective_functional
    (c : V →ₗ[𝕜] 𝕜) (hc : Function.Injective c) (W : Submodule 𝕜 V) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hcv : c v ≠ 0 := fun h => hne (hc (by simpa using h))
    apply top_unique
    intro x _
    have he : (c x / c v) • v = x := by
      apply hc
      simp only [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ (c x) hcv
    rw [← he]
    exact W.smul_mem _ hv

/-- Observability of a zero state-transition tuple forces an injective output. -/
theorem observable_zero_tuple_injective {ι : Type*}
    (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜)
    (hA : ∀ i, A i = 0) (ho : Observable A c) : Function.Injective c := by
  apply LinearMap.ker_eq_bot.mp
  apply ho (LinearMap.ker c) _ le_rfl
  intro i v hv
  simp [hA i]

/-- In degree at most one the canonical minimal polynomial transition tuple
vanishes, including the possible zero-dimensional constant-polynomial case. -/
theorem polynomialMinimalTuple_eq_zero_of_freeDegree_le_one {k : ℕ}
    (p : NCPolynomial k) (hp : freeDegree p ≤ 1) (r : Fin k) :
    polynomialMinimalTuple p r = 0 := by
  simpa [wordProduct] using wordProduct_eq_zero_of_length_ge
    (polynomialMinimalTuple p) (freeDegree p) (polynomialMinimalTuple_jointlyNilpotent p)
    [r] (by simpa using hp)

/-- A degree-one canonical state space has no proper nonzero subspace. -/
theorem polynomialMinimalState_submodule_trivial_of_freeDegree_le_one {k : ℕ}
    (p : NCPolynomial k) (hp : freeDegree p ≤ 1)
    (W : Submodule ℂ (PolynomialMinimalState p)) : W = ⊥ ∨ W = ⊤ :=
  submodule_eq_bot_or_top_of_injective_functional (polynomialMinimalOutput p)
    (observable_zero_tuple_injective _ _
      (polynomialMinimalTuple_eq_zero_of_freeDegree_le_one p hp)
      (polynomialMinimalTuple_observable p)) W

/-- Hence every tuple, including all reciprocal scalar shifts, is irreducible
on the actual constructed minimal state space of a degree-one polynomial. -/
theorem polynomialMinimalState_tupleIrreducible_of_freeDegree_le_one {k : ℕ}
    (p : NCPolynomial k) (hp : freeDegree p ≤ 1) {ι : Type*}
    (A : ι → Module.End ℂ (PolynomialMinimalState p)) : TupleIrreducible A :=
  fun W _ => polynomialMinimalState_submodule_trivial_of_freeDegree_le_one p hp W

/-- The full normalized irreducibility condition for the actual minimal pencil
of an affine self-adjoint polynomial, away from its unique singular level. -/
theorem polynomialMinimalPencil_normalizedIrreducible_of_freeDegree_le_one
    {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hdeg : freeDegree p ≤ 1)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (E : ℝ) (hE : (E : ℂ) ≠ constantTerm p) :
    NormalizedIrreducible (polynomialMinimalPencil p hp b₀ hb hr hs B) E := by
  refine ⟨(polynomialMinimalPencil_constant_invertible_iff p hp b₀ hb hr ho hs B E).mpr hE, ?_⟩
  intro W _
  let C := (descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B).reindex
    (distinguishedIndexEquiv κ)
  let c : (Fin (Fintype.card κ + 1) → ℂ) →ₗ[ℂ] ℂ :=
    (polynomialMinimalOutput p).comp C.equivFun.symm.toLinearMap
  apply submodule_eq_bot_or_top_of_injective_functional c
  exact (observable_zero_tuple_injective _ _
    (polynomialMinimalTuple_eq_zero_of_freeDegree_le_one p hdeg)
    (polynomialMinimalTuple_observable p)).comp C.equivFun.symm.injective

end PolynomialWigner
