import PolynomialWigner.PhysicalBlocks
import PolynomialWigner.ResolventDerivatives
import Mathlib.Analysis.Complex.Liouville

/-! The actual distinguished output coordinate in Lemma 3.6. Resolvent
differences and genuine spectral derivatives identify it with scalar one-point
observables, to which boundary cancellation and Cauchy estimates apply. -/
noncomputable section
open scoped BigOperators Topology
namespace PolynomialWigner

theorem trace_physicalBlockMean_mul_comm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ)
    (U V : Matrix n n (Matrix m m ℂ)) :
    Matrix.trace (physicalBlockMean a (U*V)) = Matrix.trace (physicalBlockMean a (V*U)) := by
  have ht (T : Matrix n n (Matrix m m ℂ)) :
      Matrix.trace (physicalBlockMean a T) = a*Matrix.trace (physicalBlocks.symm T) := by
    simpa only [AlgEquiv.apply_symm_apply] using trace_physicalBlockMean a (physicalBlocks.symm T)
  rw [ht, ht, map_mul, map_mul, Matrix.trace_mul_comm]

theorem distinguished_trace_difference {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ) (B J : Matrix m m ℂ)
    (K Gs Gt : Matrix n n (Matrix m m ℂ)) (zs zt : ℂ)
    (hs : (K-zs • physicalLift J)*Gs = 1)
    (ht : Gt*(K-zt • physicalLift J) = 1) (hz : zs ≠ zt) :
    Matrix.trace (J*physicalBlockMean a (Gs*physicalLift B*Gt)) =
      (Matrix.trace (B*physicalBlockMean a Gs)-Matrix.trace (B*physicalBlockMean a Gt))/(zs-zt) := by
  have hi := pencil_resolvent_identity K (physicalLift J) Gt Gs zt zs ht hs
  have hj : Gs-Gt = (zs-zt) • (Gt*physicalLift J*Gs) := by
    calc
      Gs-Gt = -(Gt-Gs) := by abel
      _ = -((zt-zs) • (Gt*physicalLift J*Gs)) := by rw [hi]
      _ = _ := by rw [← neg_smul, neg_sub]
  apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
  have hc : Matrix.trace (J*physicalBlockMean a (Gs*physicalLift B*Gt)) =
      Matrix.trace (B*physicalBlockMean a (Gt*physicalLift J*Gs)) := by
    rw [← physicalBlockMean_physicalLift_mul, ← physicalBlockMean_physicalLift_mul]
    calc
      _ = Matrix.trace (physicalBlockMean a ((physicalLift J*Gs)*(physicalLift B*Gt))) := by
        simp only [mul_assoc]
      _ = Matrix.trace (physicalBlockMean a ((physicalLift B*Gt)*(physicalLift J*Gs))) :=
        trace_physicalBlockMean_mul_comm _ _ _
      _ = _ := by simp only [mul_assoc]
  rw [hc, ← Matrix.trace_sub, ← mul_sub, ← physicalBlockMean_sub, hj]
  simp [physicalBlockMean, Matrix.trace_smul, mul_smul_comm, smul_smul,
    smul_mul_assoc, mul_comm, mul_left_comm, mul_assoc]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def projectedPhysicalTraceComplex {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ) (B : Matrix m m ℂ) :
    Matrix (m × n) (m × n) ℂ →L[ℂ] ℂ :=
  (((Matrix.traceLinearMap m ℂ ℂ).comp (LinearMap.mulLeft ℂ B)).comp
    (physicalBlockMeanLinearMap (m := m) (n := n) a)).toContinuousLinearMap

@[simp] theorem projectedPhysicalTraceComplex_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ) (B : Matrix m m ℂ)
    (T : Matrix (m × n) (m × n) ℂ) :
    projectedPhysicalTraceComplex a B T =
      Matrix.trace (B*physicalBlockMean a (physicalBlocks T)) := rfl

theorem Pencil.evaluate_spectral_affine {k d N : ℕ} (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    P.evaluate z X = P.evaluate 0 X - z • physicalBlocks.symm (physicalLift (distinguished d)) := by
  apply (physicalBlocks (m := Fin (d+1)) (n := Fin N)).injective
  rw [map_sub, map_smul, AlgEquiv.apply_symm_apply, P.physicalBlocks_evaluate,
    P.physicalBlocks_evaluate]
  ext i j a b
  by_cases hij : i=j <;>
    simp [physicalLift, Matrix.diagonal_apply, Pencil.constant, hij, sub_mul, mul_sub] <;> ring

theorem Pencil.hasDerivAt_spectralTrace {k d N : ℕ} (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (B : InternalMatrix d)
    (z : ℂ) (hz : IsUnit (P.evaluate z X)) :
    HasDerivAt (fun w => Matrix.trace (B*physicalBlockMean a (P.physicalResolvent w X)))
      (Matrix.trace (distinguished d*physicalBlockMean a (P.physicalTwoResolvent z z X B))) z := by
  let J : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ :=
    physicalBlocks.symm (physicalLift (distinguished d))
  have hd := affine_inverse_hasDerivAt (P.evaluate 0 X) J z
    (by dsimp only [J]; rwa [← P.evaluate_spectral_affine X z])
  have he := (projectedPhysicalTraceComplex (n := Fin N) a B).hasFDerivAt.comp_hasDerivAt z hd
  dsimp only [J] at he
  simp only [Function.comp_def, ← P.evaluate_spectral_affine X, ← Matrix.nonsing_inv_eq_ringInverse,
    projectedPhysicalTraceComplex_apply, map_mul, AlgEquiv.apply_symm_apply] at he
  convert he using 1
  dsimp [Pencil.physicalTwoResolvent, Pencil.physicalResolvent, J]
  rw [← physicalBlockMean_physicalLift_mul, ← physicalBlockMean_physicalLift_mul]
  calc
    _ = Matrix.trace (physicalBlockMean a ((physicalLift (distinguished d)*physicalBlocks ((P.evaluate z X)⁻¹))*
        (physicalLift B*physicalBlocks ((P.evaluate z X)⁻¹)))) := by simp only [mul_assoc]
    _ = _ := by rw [trace_physicalBlockMean_mul_comm]; simp only [mul_assoc]

theorem Pencil.distinguished_spectral_difference {k d N : ℕ} (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (B : InternalMatrix d)
    (zs zt : ℂ) (hs : IsUnit (P.evaluate zs X)) (ht : IsUnit (P.evaluate zt X))
    (hz : zs ≠ zt) :
    Matrix.trace (distinguished d*physicalBlockMean a (P.physicalTwoResolvent zs zt X B)) =
      (Matrix.trace (B*physicalBlockMean a (P.physicalResolvent zs X))-
       Matrix.trace (B*physicalBlockMean a (P.physicalResolvent zt X)))/(zs-zt) := by
  apply distinguished_trace_difference a B (distinguished d)
    (physicalBlocks (P.evaluate 0 X)) (P.physicalResolvent zs X) (P.physicalResolvent zt X) zs zt
  · rw [← AlgEquiv.apply_symm_apply physicalBlocks (physicalLift (distinguished d)),
      ← map_smul, ← map_sub, ← P.evaluate_spectral_affine X zs]
    change physicalBlocks (P.evaluate zs X)*physicalBlocks ((P.evaluate zs X)⁻¹) = 1
    rw [← map_mul, ← map_one physicalBlocks, Matrix.nonsing_inv_eq_ringInverse,
      Ring.mul_inverse_cancel _ hs]
  · rw [← AlgEquiv.apply_symm_apply physicalBlocks (physicalLift (distinguished d)),
      ← map_smul, ← map_sub, ← P.evaluate_spectral_affine X zt]
    change physicalBlocks ((P.evaluate zt X)⁻¹)*physicalBlocks (P.evaluate zt X) = 1
    rw [← map_mul, ← map_one physicalBlocks, Matrix.nonsing_inv_eq_ringInverse,
      Ring.inverse_mul_cancel _ ht]
  · exact hz

/-- Off-real spectral circles stay inside the invertibility domain. -/
theorem im_ne_zero_on_closedBall {z w : ℂ} {r : ℝ}
    (hr : r < |z.im|) (hw : w ∈ Metric.closedBall z r) : w.im ≠ 0 := by
  intro hzero
  have hnorm : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hle := Complex.abs_im_le_norm (w-z)
  simp only [Complex.sub_im, hzero, zero_sub, abs_neg] at hle
  linarith

/-- Cauchy's estimate applied to the actual averaged local-law error gives the
same-sign distinguished coordinate, including the explicit loss of one radius. -/
theorem Pencil.distinguished_sameSign_cauchy_bound {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ j, (X j).conjTranspose = X j)
    (a : ℂ) (B : InternalMatrix d) (z : ℂ) {r ε : ℝ} (hr : 0 < r)
    (hrz : r < |z.im|) (g : ℂ → ℂ) (hg : DiffContOnCl ℂ g (Metric.ball z r))
    (he : ∀ w ∈ Metric.sphere z r,
      ‖Matrix.trace (B*physicalBlockMean a (P.physicalResolvent w X))-g w‖ ≤ ε) :
    ‖Matrix.trace (distinguished d*physicalBlockMean a (P.physicalTwoResolvent z z X B))‖ ≤
      ‖deriv g z‖+ε/r := by
  let f : ℂ → ℂ := fun w => Matrix.trace (B*physicalBlockMean a (P.physicalResolvent w X))
  have hu (w : ℂ) (hw : w ∈ Metric.closedBall z r) : IsUnit (P.evaluate w X) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (hP N X w hX (im_ne_zero_on_closedBall hrz hw)).1)
  have hf : DiffContOnCl ℂ f (Metric.ball z r) := by
    apply DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall z r) _ (Set.Subset.refl _)
    intro w hw
    exact (P.hasDerivAt_spectralTrace X a B w (hu w hw)).differentiableAt.differentiableWithinAt
  have hd := P.hasDerivAt_spectralTrace X a B z (hu z (Metric.mem_closedBall_self hr.le))
  have hdg := (hg.differentiableAt Metric.isOpen_ball (Metric.mem_ball_self hr)).hasDerivAt
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hf.sub hg) he
  change ‖deriv (fun w => Matrix.trace (B*physicalBlockMean a (P.physicalResolvent w X))-g w) z‖ ≤ ε/r at hb
  rw [(hd.sub hdg).deriv] at hb
  calc
    _ = ‖(Matrix.trace (distinguished d*physicalBlockMean a (P.physicalTwoResolvent z z X B))-
        deriv g z)+deriv g z‖ := by congr 1; ring
    _ ≤ ‖Matrix.trace (distinguished d*physicalBlockMean a (P.physicalTwoResolvent z z X B))-
        deriv g z‖+‖deriv g z‖ := norm_add_le _ _
    _ ≤ _ := by linarith

theorem regular_boundary_trace_cancellation {d : ℕ} (b : BoundaryData d)
    (B : InternalMatrix d) (hB : Matrix.trace (b.P*B) = 0) :
    Matrix.trace (B*b.plus) = Matrix.trace (B*b.minus) := by
  have hBP : Matrix.trace (B*b.P) = 0 := by rwa [Matrix.trace_mul_comm]
  simp [BoundaryData.plus, BoundaryData.minus, mul_add, mul_sub,
    mul_smul_comm, Matrix.trace_add, Matrix.trace_sub, hBP]

/-- Boundary regularity cancels the jump before division by the spectral gap.
Only the averaged one-point errors and deterministic boundary errors remain. -/
theorem Pencil.distinguished_oppositeSign_bound {k d N : ℕ} (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (B : InternalMatrix d)
    (b : BoundaryData d) (hB : Matrix.trace (b.P*B) = 0)
    (zs zt : ℂ) (hs : IsUnit (P.evaluate zs X)) (ht : IsUnit (P.evaluate zt X))
    {η C ε : ℝ} (hη : 0 < η) (hgap : ‖zs-zt‖ = 2*η)
    (Ms Mt : InternalMatrix d)
    (hEs : ‖Matrix.trace (B*(physicalBlockMean a (P.physicalResolvent zs X)-Ms))‖ ≤ ε)
    (hEt : ‖Matrix.trace (B*(physicalBlockMean a (P.physicalResolvent zt X)-Mt))‖ ≤ ε)
    (hMs : ‖Matrix.trace (B*(Ms-b.plus))‖ ≤ C*η)
    (hMt : ‖Matrix.trace (B*(Mt-b.minus))‖ ≤ C*η) :
    ‖Matrix.trace (distinguished d*physicalBlockMean a (P.physicalTwoResolvent zs zt X B))‖ ≤
      C+ε/η := by
  have hz : zs ≠ zt := by
    intro heq
    simp only [heq, sub_self, norm_zero] at hgap
    linarith
  have hbs : ‖Matrix.trace (B*physicalBlockMean a (P.physicalResolvent zs X))-
      Matrix.trace (B*b.plus)‖ ≤ ε+C*η := by
    calc
      _ = ‖Matrix.trace (B*(physicalBlockMean a (P.physicalResolvent zs X)-Ms))+
        Matrix.trace (B*(Ms-b.plus))‖ := by congr 1; simp only [mul_sub, Matrix.trace_sub]; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hEs hMs)
  have hbt : ‖Matrix.trace (B*physicalBlockMean a (P.physicalResolvent zt X))-
      Matrix.trace (B*b.plus)‖ ≤ ε+C*η := by
    rw [regular_boundary_trace_cancellation b B hB]
    calc
      _ = ‖Matrix.trace (B*(physicalBlockMean a (P.physicalResolvent zt X)-Mt))+
        Matrix.trace (B*(Mt-b.minus))‖ := by congr 1; simp only [mul_sub, Matrix.trace_sub]; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hEt hMt)
  rw [P.distinguished_spectral_difference X a B zs zt hs ht hz, norm_div, hgap]
  apply (div_le_iff₀ (by positivity : 0 < 2*η)).mpr
  have hsum := norm_sub_le
    (Matrix.trace (B*physicalBlockMean a (P.physicalResolvent zs X))-Matrix.trace (B*b.plus))
    (Matrix.trace (B*physicalBlockMean a (P.physicalResolvent zt X))-Matrix.trace (B*b.plus))
  rw [sub_sub_sub_cancel_right] at hsum
  have heq : (C+ε/η)*(2*η) = 2*(ε+C*η) := by field_simp; ring
  rw [heq]
  linarith

theorem vertical_spectral_gap (E η : ℝ) (hη : 0 ≤ η) :
    ‖((E:ℂ)+(η:ℂ)*Complex.I)-((E:ℂ)-(η:ℂ)*Complex.I)‖ = 2*η := by
  have heq : ((E:ℂ)+(η:ℂ)*Complex.I)-((E:ℂ)-(η:ℂ)*Complex.I) = (2:ℂ)*(η:ℂ)*Complex.I := by ring
  rw [heq, norm_mul, norm_mul]
  simp [Complex.norm_real, abs_of_nonneg hη]

/-- The Cauchy circle loses at most a factor two in imaginary height. -/
theorem half_height_circle_lower_im {z w : ℂ} {η : ℝ}
    (hz : |z.im| = η) (hw : w ∈ Metric.sphere z (η/2)) : η/2 ≤ |w.im| := by
  have hnorm : ‖z-w‖ = η/2 := by
    simpa only [Metric.mem_sphere, dist_eq_norm, norm_sub_rev] using hw
  have h₁ := abs_sub_abs_le_abs_sub z.im w.im
  have h₂ := Complex.abs_im_le_norm (z-w)
  rw [Complex.sub_im, hnorm] at h₂
  rw [hz] at h₁
  linarith

/-- The averaged local-law scale on a genuine spectral circle gives the
`(N η²)⁻¹` correction in the same-sign case of Lemma 3.6. -/
theorem Pencil.distinguished_sameSign_localLaw_scale {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0 < N)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ j, (X j).conjTranspose = X j)
    (a : ℂ) (B : InternalMatrix d) (z : ℂ) {η δ C : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ)
    (hz : |z.im| = η) (g : ℂ → ℂ)
    (hg : DiffContOnCl ℂ g (Metric.ball z (η/2))) (hD : ‖deriv g z‖ ≤ C)
    (he : ∀ w ∈ Metric.sphere z (η/2),
      ‖Matrix.trace (B*physicalBlockMean a (P.physicalResolvent w X))-g w‖ ≤
        δ/((N:ℝ)*|w.im|)) :
    ‖Matrix.trace (distinguished d*physicalBlockMean a (P.physicalTwoResolvent z z X B))‖ ≤
      C+4*δ/((N:ℝ)*η^2) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere z (η/2)) :
      ‖Matrix.trace (B*physicalBlockMean a (P.physicalResolvent w X))-g w‖ ≤
        2*δ/((N:ℝ)*η) := by
    have him := half_height_circle_lower_im hz hw
    apply (he w hw).trans
    calc
      δ/((N:ℝ)*|w.im|) ≤ δ/((N:ℝ)*(η/2)) :=
        div_le_div_of_nonneg_left hδ (by positivity) (mul_le_mul_of_nonneg_left him hNr.le)
      _ = _ := by field_simp; ring
  have hb := P.distinguished_sameSign_cauchy_bound p hP X hX a B z
    (by positivity : 0 < η/2) (by rw [hz]; linarith) g hg hcircle
  have hs : (2*δ/((N:ℝ)*η))/(η/2) = 4*δ/((N:ℝ)*η^2) := by field_simp; ring
  rw [hs] at hb
  exact hb.trans (add_le_add_right hD _)

end PolynomialWigner
