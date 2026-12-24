import PolynomialWigner_Paper.Projection
import PolynomialWigner_Paper.Kernel
import PolynomialWigner_Paper.Generic

/-! Proposition 3.12, conditional on the separate algebraic input 3.11(b). -/
noncomputable section
namespace PolynomialWigner.Paper45
open scoped Matrix
set_option maxHeartbeats 1400000
variable {k : ℕ} {p : NCPolynomial k}

theorem normalizedKernels (L : Realization p) (hm : Minimal L) (hn : Nonconstant p)
    (z : ℂ) (hz : z ≠ constantTerm p) :
    let A := fun i => (L.P.constant z)⁻¹ * L.P.K i
    TrivialKernel A ∧ TrivialKernel (fun i => (A i)ᴴ) := by
  let M := L.P.constant z
  have he : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (detConstantNe L z hz))
  constructor
  · intro x hx
    apply noCommonKernel L hm hn
    intro r
    have e := congrArg (fun v => M *ᵥ v) (hx r)
    change M *ᵥ ((M⁻¹ * L.P.K r) *ᵥ x) = M *ᵥ 0 at e
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, he, Matrix.one_mul, Matrix.mulVec_zero] at e
  · intro x hx
    have h : M⁻¹ᴴ *ᵥ x = 0 := by
      apply noCommonKernel L hm hn
      intro r
      have e := hx r
      dsimp only at e
      rw [Matrix.conjTranspose_mul,L.P.hermitian, ← Matrix.mulVec_mulVec] at e
      exact e
    have h' := congrArg (fun v => Mᴴ *ᵥ v) h
    dsimp only at h'
    rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (detConstantNe L z hz)),Matrix.conjTranspose_one,
      Matrix.one_mulVec,Matrix.mulVec_zero] at h'
    exact h'

theorem normalizedAtom (z : ℂ) (hz : z ≠ constantTerm p)
    (hi : Irreducible (p - algebraMap ℂ (NCPolynomial k) z)) :
    Irreducible (normalizedLevel p z) ∧ constantTerm (normalizedLevel p z) = 1 := by
  have hd := sub_ne_zero.mpr hz.symm
  constructor
  · rw [normalizedLevel, Algebra.smul_def]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (inv_ne_zero hd)).map
      (algebraMap ℂ (NCPolynomial k)))).mpr hi
  · rw [normalizedLevel, constantTerm, map_smul,map_sub,AlgHom.commutes, smul_eq_mul]
    exact inv_mul_cancel₀ hd

theorem nonconstantOfAtom (z : ℂ) (hi : Irreducible (p - algebraMap ℂ (NCPolynomial k) z)) :
    Nonconstant p := by
  intro a ha
  rw [ha, ← map_sub] at hi
  by_cases h : a-z = 0
  · rw [h,map_zero] at hi
    exact hi.ne_zero rfl
  · exact hi.not_isUnit ((isUnit_iff_ne_zero.mpr h).map _)

theorem normalizedIrreducible_of_atoms (atoms : EventualGenericAtoms k) :
    IrreducibilityAtLevels p := by
  intro L hm E hz hi
  obtain ⟨ha,h₁⟩ := normalizedAtom E hz hi
  obtain ⟨N,hN⟩ := atoms _ ha h₁
  obtain ⟨hk,hk'⟩ := normalizedKernels L hm (nonconstantOfAtom E hi) E hz
  refine ⟨detConstantNe L E hz,noInvariantSubspace _ hk hk' N ?_⟩
  intro m h
  rw [genericDetIdentity L E hz]
  exact hN m h

theorem genericRS_of_atoms (atoms : EventualGenericAtoms k) : GenericRS p :=
  genericRS_of_levels (normalizedIrreducible_of_atoms atoms)

#print axioms normalizedKernels
#print axioms normalizedIrreducible_of_atoms
#print axioms genericRS_of_atoms
end PolynomialWigner.Paper45
