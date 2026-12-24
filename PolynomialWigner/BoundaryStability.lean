import PolynomialWigner.PositiveMap
import PolynomialWigner.Regularity
import PolynomialWigner.Algebra

/-!
# Proposition 2.10 in the article's boundary-data interface

The analytic existence of a boundary limit is separate. Once that limit satisfies
the boundary Dyson equation, normalized irreducibility implies `ConditionS`.
All positive-map, kernel, conjugation, and trace arguments are proved in `PositiveMap`.
-/

noncomputable section
open scoped BigOperators ComplexOrder Matrix Topology
open Matrix Filter

namespace PolynomialWigner

attribute [local instance] Matrix.normedAddCommGroup

variable {k d : ℕ}

/-- The distinguished rank-one projection is Hermitian. -/
theorem distinguished_hermitian : (distinguished d).IsHermitian := by
  ext i j
  simp [distinguished, Matrix.conjTranspose_apply, and_comm]

/-- The pencil's constant part is Hermitian on the real line. -/
theorem Pencil.constant_hermitian (L : Pencil k d) (E : ℝ) :
    (L.constant E).IsHermitian := by
  simp only [Matrix.IsHermitian, Pencil.constant, Matrix.conjTranspose_sub,
    L.hermitian₀, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    distinguished_hermitian.eq]

/-- The variance operator preserves adjoints. -/
theorem Pencil.variance_conjTranspose (L : Pencil k d) (R : InternalMatrix d) :
    (L.variance R)ᴴ = L.variance Rᴴ := by
  simp only [Pencil.variance, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    L.hermitian, mul_assoc]

/-- The two boundary branches are adjoints. -/
theorem BoundaryData.plus_adjoint (b : BoundaryData d) : b.plusᴴ = b.minus := by
  simp [BoundaryData.plus, BoundaryData.minus, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, b.hermitianU, b.hermitianP, Complex.star_def,
    Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- A positive physical density makes the matrix density nonzero. -/
theorem BoundaryData.density_ne_zero (b : BoundaryData d) : b.P ≠ 0 := by
  intro h
  have hp := b.sigma_pos
  simp [h] at hp

/-- The jump between branches is exactly `2 i P`. -/
theorem BoundaryData.jump (b : BoundaryData d) :
    b.plus - b.minus = (2 * Complex.I) • b.P := by
  simp only [BoundaryData.plus, BoundaryData.minus]
  rw [two_mul, add_smul]
  abel

/-- The algebraic boundary Dyson equation, stated without totalized matrix inverses. -/
def BoundaryDysonEquation (L : Pencil k d) (E : ℝ) (b : BoundaryData d) : Prop :=
  (L.constant E - L.variance b.plus) * b.plus = 1

/-- Boundary Dyson gives genuine invertibility. -/
theorem boundary_plus_isUnit (L : Pencil k d) (E : ℝ) (b : BoundaryData d)
    (h : BoundaryDysonEquation L E b) : IsUnit b.plus := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have ht := congrArg Matrix.det h
  simp only [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at ht
  exact zero_ne_one ht

/-- The adjoint branch satisfies the same boundary Dyson equation. -/
theorem boundary_minus_dyson (L : Pencil k d) (E : ℝ) (b : BoundaryData d)
    (h : BoundaryDysonEquation L E b) :
    (L.constant E - L.variance b.minus) * b.minus = 1 := by
  have ht := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (L.constant_hermitian E).eq, L.variance_conjTranspose, b.plus_adjoint] at ht
  exact Matrix.mul_eq_one_comm.mp ht

/-- Both identities in equation (2.17), proved by subtracting the two Dyson equations. -/
theorem boundary_density_fixed (L : Pencil k d) (E : ℝ) (b : BoundaryData d)
    (h : BoundaryDysonEquation L E b) :
    b.P = b.plus * L.variance b.P * b.minus ∧
    b.P = b.minus * L.variance b.P * b.plus := by
  have hm := boundary_minus_dyson L E b h
  have hp : b.plus * (L.constant E - L.variance b.plus) = 1 := Matrix.mul_eq_one_comm.mp h
  have hm' : b.minus * (L.constant E - L.variance b.minus) = 1 := Matrix.mul_eq_one_comm.mp hm
  constructor
  · exact mixed_density_fixed (varianceMap L.K) _ _ _ _ (2 * Complex.I)
      (mul_ne_zero (by norm_num) Complex.I_ne_zero) hp hm b.jump
  · apply mixed_density_fixed (varianceMap L.K) _ _ _ _ (-(2 * Complex.I))
      (neg_ne_zero.mpr (mul_ne_zero (by norm_num) Complex.I_ne_zero)) hm' h
    rw [neg_smul, ← b.jump, neg_sub]

/-- Transfer the article's invariant-subspace definition on functions to its
unitarily equivalent Euclidean space, without assuming any irreducibility step. -/
theorem normalizedIrreducible_euclidean (L : Pencil k d) (E : ℝ)
    (h : NormalizedIrreducible L E) :
    MatrixTupleIrreducible (fun i => (L.constant E)⁻¹ * L.K i) := by
  intro W hW
  let e := WithLp.linearEquiv 2 ℂ (Fin (d + 1) → ℂ)
  have hImage : ∀ r v, v ∈ W.map e.toLinearMap →
      ((L.constant E)⁻¹ * L.K r).mulVec v ∈ W.map e.toLinearMap := by
    intro r v hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨(((L.constant E)⁻¹ * L.K r).toEuclideanLin) w, hW r w hw, ?_⟩
    rfl
  rcases h.2 _ hImage with hb | ht
  · exact Or.inl ((Submodule.map_eq_bot_iff (e := e)).mp hb)
  · exact Or.inr ((Submodule.map_eq_top_iff (e := e)).mp ht)

/-- Proposition 2.10: normalized irreducibility and the boundary Dyson equation
force positive definite density and the exact two mixed one-dimensional kernels. -/
theorem conditionS_of_boundaryDyson_normalizedIrreducible
    (L : Pencil k d) (E : ℝ) (b : BoundaryData d)
    (hDyson : BoundaryDysonEquation L E b) (hIrred : NormalizedIrreducible L E) :
    b.P.PosDef ∧ ConditionS L b := by
  have hM := boundary_plus_isUnit L E b hDyson
  have hK : IsUnit (L.constant E) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hIrred.1)
  have hDyson' : L.constant E = b.plus⁻¹ + ∑ i, L.K i * b.plus * L.K i := by
    have hi := Matrix.inv_eq_left_inv hDyson
    change b.plus⁻¹ = L.constant E - L.variance b.plus at hi
    rw [hi]
    change L.constant E = (L.constant E - L.variance b.plus) + L.variance b.plus
    exact (sub_add_cancel _ _).symm
  obtain ⟨hPlus, hMinus⟩ := boundary_density_fixed L E b hDyson
  have hNonzero : ∃ i, L.K i ≠ 0 := by
    classical
    by_contra! hAll
    have hZero : L.variance b.P = 0 := by simp [Pencil.variance, hAll]
    apply b.density_ne_zero
    simpa only [hZero, mul_zero, zero_mul] using hPlus
  have hh := irreducible_pencil_single_mixed_mode b.plus (L.constant E) b.P L.K hM hK
    (L.constant_hermitian E) L.hermitian hDyson' (normalizedIrreducible_euclidean L E hIrred)
    b.positiveP b.density_ne_zero
    (by simpa only [b.plus_adjoint, Pencil.variance] using hPlus.symm)
    (by simpa only [b.plus_adjoint, Pencil.variance] using hMinus.symm) hNonzero
  obtain ⟨hPd, hFixPlus, hFixMinus, hTrace⟩ := hh
  have hTrace' : 0 < Matrix.trace (L.variance b.P * b.P) := by
    simpa only [Pencil.variance, Finset.sum_mul, Matrix.trace_sum] using hTrace
  refine ⟨hPd, ?_, ?_, ?_, ?_⟩
  · intro R
    rw [Pencil.stability, sub_eq_zero, eq_comm]
    simpa only [b.plus_adjoint, Pencil.variance] using hFixPlus R
  · intro R
    rw [Pencil.stability, sub_eq_zero, eq_comm]
    simpa only [b.plus_adjoint, Pencil.variance] using hFixMinus R
  · exact (Complex.pos_iff.mp hTrace').1
  · exact (Complex.pos_iff.mp hTrace').2.symm

/-- Passing to the upper boundary in the polynomial Dyson identity requires only
the actual boundary limit, not continuity of a totalized matrix inverse. -/
theorem boundaryDyson_of_tendsto (L : Pencil k d) (D : DysonData L)
    (E : ℝ) (b : BoundaryData d)
    (hLimit : Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 b.plus)) : BoundaryDysonEquation L E b := by
  let z := fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (E : ℂ)) := by
    have hc : Continuous z := continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)
    simpa only [z, Complex.ofReal_zero, zero_mul, add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hConst : Continuous L.constant :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hVar : Continuous L.variance := (varianceMap L.K).continuous_of_finiteDimensional
  have hp : Tendsto (fun η : ℝ =>
      (L.constant (z η) - L.variance (D.M (z η))) * D.M (z η)) (𝓝[>] 0)
      (𝓝 ((L.constant E - L.variance b.plus) * b.plus)) :=
    (((hConst.tendsto E).comp hz).sub ((hVar.tendsto b.plus).comp hLimit)).mul hLimit
  have he : (fun η : ℝ =>
      (L.constant (z η) - L.variance (D.M (z η))) * D.M (z η)) =ᶠ[𝓝[>] 0]
      (fun _ => 1) := by
    filter_upwards [eventually_mem_nhdsWithin] with η hη
    have hzIm : (z η).im ≠ 0 := by
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
      exact ne_of_gt hη
    rw [← D.dyson (z η) hzIm]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible (z η) hzIm))
  exact tendsto_nhds_unique hp (tendsto_const_nhds.congr' he.symm)

/-- Proposition 2.10 using the original `DysonData` and the physical boundary
limit. Its conclusion is the existing `ConditionS`, with no fixed-space or
positivity conclusion included among the hypotheses. -/
theorem conditionS_of_normalizedIrreducible_of_tendsto
    (L : Pencil k d) (D : DysonData L) (E : ℝ) (b : BoundaryData d)
    (hIrred : NormalizedIrreducible L E)
    (hLimit : Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 b.plus)) : b.P.PosDef ∧ ConditionS L b :=
  conditionS_of_boundaryDyson_normalizedIrreducible L E b
    (boundaryDyson_of_tendsto L D E b hLimit) hIrred

end PolynomialWigner
