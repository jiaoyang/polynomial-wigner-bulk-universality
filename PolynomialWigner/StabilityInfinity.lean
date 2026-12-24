import PolynomialWigner.StabilityCompactBounds
import PolynomialWigner.InfiniteStability

/-!
# Actual stability at the auxiliary limit

For a Hermitian limiting Dyson matrix, joint nilpotency of the tuple M K_r
forces the determinant of its actual stability operator to equal one. The
compactness argument then supplies uniform inverse bounds near infinity.
-/
noncomputable section
open scoped Topology BigOperators
open Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

/-- The coordinate stability operator is exactly one minus the limiting Kraus map. -/
theorem fieldStabilityLinear_eq_one_sub_kraus (L : Pencil k d) (M : InternalMatrix d)
    (hM : M.conjTranspose = M) :
    fieldStabilityLinear L.K M M = 1 - matrixKrausEnd (fun r => M * L.K r) := by
  ext R : 1
  change R - M * (∑ r, L.K r * R * L.K r) * M =
    R - krausMap (fun r => M * L.K r) R
  rw [krausMap_mul_selfadjoint M L.K hM L.hermitian]

/-- Equation (2.25) for the actual coordinate determinant of pencil stability. -/
theorem Pencil.stabilityDeterminant_eq_one_of_jointlyNilpotent (L : Pencil k d)
    (M : InternalMatrix d) (hM : M.conjTranspose = M) (ν : ℕ)
    (hNil : JointlyNilpotentAt (fun r => M * L.K r) ν) :
    L.stabilityDeterminant M M = 1 := by
  unfold Pencil.stabilityDeterminant fieldStabilityMatrix
  rw [LinearMap.det_toMatrix, fieldStabilityLinear_eq_one_sub_kraus L M hM]
  exact matrixKraus_stability_det _ ν hNil

/-- Joint nilpotency supplies injectivity at the limit, without assuming it. -/
theorem Pencil.stability_injective_of_jointlyNilpotent (L : Pencil k d)
    (M : InternalMatrix d) (hM : M.conjTranspose = M) (ν : ℕ)
    (hNil : JointlyNilpotentAt (fun r => M * L.K r) ν) :
    Function.Injective (L.stability M M) := by
  apply L.stability_injective_of_determinant_ne_zero
  rw [L.stabilityDeterminant_eq_one_of_jointlyNilpotent M hM ν hNil]
  exact one_ne_zero

/-- The limiting nilpotency computation gives genuine uniform inverse bounds
along every path converging to the auxiliary matrix. -/
theorem stability_bounds_of_nilpotent_limit (L : Pencil k d)
    {α : Type*} {l : Filter α} (M : α → InternalMatrix d) (Mlimit : InternalMatrix d)
    (hlim : Tendsto M l (𝓝 Mlimit)) (hHerm : Mlimit.conjTranspose = Mlimit)
    (ν : ℕ) (hNil : JointlyNilpotentAt (fun r => Mlimit * L.K r) ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in l, StableWithBound (L.stability (M x) (M x)) C :=
  stability_bounded_of_tendsto L hlim
    (L.stability_injective_of_jointlyNilpotent Mlimit hHerm ν hNil)

/-- The all-height regularity assembly uses the proved nilpotent limit,
rather than a separate assumption of limiting stability. -/
theorem conditionR_of_closed_strip_and_nilpotent_limit {L : Pencil k d} (D : DysonData L)
    (E δ : ℝ) (hδ : 0 < δ) (M : ℂ → InternalMatrix d)
    (hM : ContinuousOn M {z : ℂ | |z.re - E| ≤ δ ∧ 0 ≤ z.im})
    (heq : ∀ z : ℂ, |z.re - E| < δ → 0 < z.im → M z = D.M z)
    (hdet : ∀ z : ℂ, |z.re - E| ≤ δ → 0 ≤ z.im →
      L.stabilityDeterminant (M z) (M z) ≠ 0)
    (Mlimit : InternalMatrix d)
    (hlim : Tendsto M (cocompact ℂ ⊓ 𝓟 {z : ℂ | |z.re - E| ≤ δ ∧ 0 ≤ z.im}) (𝓝 Mlimit))
    (hHerm : Mlimit.conjTranspose = Mlimit)
    (ν : ℕ) (hNil : JointlyNilpotentAt (fun r => Mlimit * L.K r) ν) : ConditionR D E :=
  conditionR_of_closed_strip_extension D E δ hδ M hM heq hdet Mlimit hlim
    (L.stability_injective_of_jointlyNilpotent Mlimit hHerm ν hNil)

/-- Far enough along a closed vertical half-strip, every point lies in the
open upper half-plane: the bottom segment is compact. -/
theorem eventually_upper_in_closed_strip (E δ : ℝ) :
    ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 {z : ℂ | |z.re - E| ≤ δ ∧ 0 ≤ z.im}, 0 < z.im := by
  have hK : IsCompact (Complex.ofReal '' Set.Icc (E - δ) (E + δ)) :=
    isCompact_Icc.image Complex.continuous_ofReal
  rw [eventually_inf_principal]
  filter_upwards [hK.compl_mem_cocompact] with z hz hs
  by_contra hi
  have him : z.im = 0 := le_antisymm (le_of_not_gt hi) hs.2
  apply hz
  refine ⟨z.re, ?_, ?_⟩
  · have ha := abs_le.mp hs.1
    constructor <;> linarith [ha.1, ha.2]
  · apply Complex.ext <;> simp [him]

/-- A boundary patch does not change the limit at infinity on a closed strip.
Only its equality with the physical branch at positive heights is needed. -/
theorem tendsto_closed_strip_patch {F : Type*} [TopologicalSpace F]
    (E δ : ℝ) (M D : ℂ → F) (Mlimit : F)
    (heq : ∀ z : ℂ, |z.re - E| ≤ δ → 0 < z.im → M z = D z)
    (hlim : Tendsto D (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 Mlimit)) :
    Tendsto M (cocompact ℂ ⊓ 𝓟 {z : ℂ | |z.re - E| ≤ δ ∧ 0 ≤ z.im}) (𝓝 Mlimit) := by
  let l := cocompact ℂ ⊓ 𝓟 {z : ℂ | |z.re - E| ≤ δ ∧ 0 ≤ z.im}
  have hu : ∀ᶠ z in l, 0 < z.im := eventually_upper_in_closed_strip E δ
  have hle : l ≤ cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im} :=
    le_inf inf_le_left (le_principal_iff.mpr hu)
  have hevent : M =ᶠ[l] D := by
    change ∀ᶠ z in cocompact ℂ ⊓ 𝓟 {z : ℂ | |z.re - E| ≤ δ ∧ 0 ≤ z.im}, M z = D z
    rw [eventually_inf_principal]
    have hu' := eventually_inf_principal.mp hu
    filter_upwards [hu'] with z hz hs
    exact heq z hs.1 (hz hs)
  exact (hlim.mono_left hle).congr' hevent.symm

end PolynomialWigner
