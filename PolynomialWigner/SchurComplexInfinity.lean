import PolynomialWigner.PencilSchurRepresentation
import PolynomialWigner.OperatorResolvent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! The finite-matrix background in Lemma 2.1 is the actual limit at complex
infinity on the resolvent's off-real domain, with an `O(1/|z|)` remainder. -/
noncomputable section
open scoped Topology Matrix.L2OpNorm
open Filter Asymptotics
namespace PolynomialWigner

private theorem inverse_neg_ring {R : Type*} [Ring R] (a : R) :
    Ring.inverse (-a)=-Ring.inverse a := by
  by_cases ha : IsUnit a
  · obtain ⟨u,rfl⟩ := ha
    rw [Ring.inverse_unit]
    exact Ring.inverse_unit (-u)
  · have hn : ¬IsUnit (-a) := fun h=>ha (by simpa only [neg_neg] using h.neg)
    rw [Ring.inverse_non_unit _ hn,Ring.inverse_non_unit _ ha,neg_zero]

theorem matrix_shift_inverse_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) :
    (fun z:ℂ=>(H-z • 1)⁻¹)=O[cocompact ℂ] (fun z:ℂ=>z⁻¹) := by
  have h := (spectrum.resolvent_isBigO_inv (𝕜:=ℂ) H).neg_left
  rw [Metric.cobounded_eq_cocompact] at h
  apply h.congr_left
  intro z
  rw [Matrix.nonsing_inv_eq_ringInverse,_root_.resolvent,Algebra.algebraMap_eq_smul_one]
  rw [←inverse_neg_ring,neg_sub]

namespace Pencil.SchurRepresentation
variable {k d N : ℕ} {P : Pencil k d}
  {X : Fin k→Matrix (Fin N) (Fin N) ℂ}

/-- The algebraic Schur representation's actual background has the same decay
rate as its physical Hermitian resolvent, in Euclidean operator norm. -/
theorem inverse_sub_background_isBigO (S : P.SchurRepresentation X) :
    (fun z=>(P.evaluate z X)⁻¹-S.D)
      =O[cocompact ℂ ⊓ 𝓟 {z:ℂ | z.im≠0}] (fun z:ℂ=>z⁻¹) := by
  let F : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ]
      Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ :=
    { toFun := fun G=>S.V*G*S.V.conjTranspose
      map_add' := by intro A B; simp only [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intro c A; simp only [Matrix.mul_smul,Matrix.smul_mul];rfl }
  have hF := F.toContinuousLinearMap.isBoundedLinearMap.isBigO_comp
    (f:=fun z:ℂ=>(S.H-z • 1)⁻¹) (cocompact ℂ)
  have h : (fun z=>F ((S.H-z • 1)⁻¹))
      =O[cocompact ℂ ⊓ 𝓟 {z:ℂ | z.im≠0}] (fun z:ℂ=>z⁻¹) :=
    (hF.trans (matrix_shift_inverse_isBigO S.H)).mono inf_le_left
  apply h.congr' ?_ EventuallyEq.rfl
  filter_upwards [show ∀ᶠ z:ℂ in cocompact ℂ ⊓ 𝓟 {z:ℂ | z.im≠0},z.im≠0 from
    Filter.Eventually.filter_mono inf_le_right (by simp)] with z hz
  change S.V*(S.H-z • 1)⁻¹*S.V.conjTranspose=(P.evaluate z X)⁻¹-S.D
  rw [S.inverse_eq z hz]
  simp only [add_sub_cancel_left]

/-- The literal `G∞=lim|z|→∞ G(z)` statement on the off-real domain of the
article's generalized resolvent. -/
theorem tendsto_inverse_background (S : P.SchurRepresentation X) :
    Tendsto (fun z=>(P.evaluate z X)⁻¹)
      (cocompact ℂ ⊓ 𝓟 {z:ℂ | z.im≠0}) (𝓝 S.D) := by
  have hi : Tendsto (fun z:ℂ=>z⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using
      (tendsto_inv₀_cobounded (α:=ℂ))
  have h := S.inverse_sub_background_isBigO.trans_tendsto (hi.mono_left inf_le_left)
  have hh := h.add_const S.D
  simpa only [sub_add_cancel,zero_add] using hh

theorem eventually_norm_inverse_sub_background_le (S : P.SchurRepresentation X) :
    ∃C:ℝ,0<C ∧ ∀ᶠ z in cocompact ℂ ⊓ 𝓟 {z:ℂ | z.im≠0},
      ‖(P.evaluate z X)⁻¹-S.D‖≤C/‖z‖ := by
  obtain ⟨C,hC,h⟩ := S.inverse_sub_background_isBigO.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h.bound] with z hz
  simpa only [norm_inv,div_eq_mul_inv] using hz

end Pencil.SchurRepresentation
end PolynomialWigner
