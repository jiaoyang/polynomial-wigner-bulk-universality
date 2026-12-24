import PolynomialWigner.GermDeterminant
import PolynomialWigner.AlgebraicGermExceptional
import Mathlib.LinearAlgebra.Determinant

/-!
# The actual determinant of the Dyson stability operator

The stability operator is represented in the matrix-unit basis. Its entries
and determinant are algebraic expressions in the Dyson entries. This connects
injectivity at one point to a finite exceptional set for same-sign stability.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Polynomial
namespace PolynomialWigner

section Coordinates
variable {F n ι : Type*} [CommRing F] [Fintype n] [DecidableEq n] [Fintype ι]

/-- The matrix stability map over an arbitrary field. -/
def fieldStabilityLinear (K : ι → Matrix n n F) (M T : Matrix n n F) :
    Matrix n n F →ₗ[F] Matrix n n F where
  toFun R := R - M * (∑ r, K r * R * K r) * T
  map_add' R S := by simp [mul_add, add_mul, Finset.sum_add_distrib]; abel
  map_smul' a R := by simp [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, smul_sub]

/-- Coordinates of stability in the matrix-unit basis. -/
def fieldStabilityMatrix (K : ι → Matrix n n F) (M T : Matrix n n F) :
    Matrix (n × n) (n × n) F :=
  LinearMap.toMatrix (Matrix.stdBasis F n n) (Matrix.stdBasis F n n)
    (fieldStabilityLinear K M T)

omit [DecidableEq n] in
theorem stdMatrixBasis_repr (R : Matrix n n F) (i : n × n) :
    (Matrix.stdBasis F n n).repr R i = R i.1 i.2 := by
  simp [Matrix.stdBasis]

@[simp] theorem fieldStabilityMatrix_apply (K : ι → Matrix n n F)
    (M T : Matrix n n F) (i j : n × n) :
    fieldStabilityMatrix K M T i j =
      (Matrix.stdBasisMatrix j.1 j.2 1 - M *
        (∑ r, K r * Matrix.stdBasisMatrix j.1 j.2 1 * K r) * T : Matrix n n F) i.1 i.2 := by
  rw [fieldStabilityMatrix, LinearMap.toMatrix_apply, stdMatrixBasis_repr,
    Matrix.stdBasis_eq_stdBasisMatrix]
  rfl

end Coordinates

section Invertibility
variable {F n ι : Type*} [Field F] [Fintype n] [DecidableEq n] [Fintype ι]

/-- Injectivity is sufficient for the determinant to be nonzero. -/
theorem fieldStabilityMatrix_det_ne_zero (K : ι → Matrix n n F)
    (M T : Matrix n n F) (h : Function.Injective (fieldStabilityLinear K M T)) :
    (fieldStabilityMatrix K M T).det ≠ 0 := by
  rw [fieldStabilityMatrix, LinearMap.det_toMatrix]
  intro hz
  have hh := LinearMap.bot_lt_ker_of_det_eq_zero hz
  rw [LinearMap.ker_eq_bot.mpr h] at hh
  exact lt_irrefl _ hh

/-- Conversely, nonzero coordinate determinant proves injectivity of stability. -/
theorem fieldStabilityMatrix_injective_of_det_ne_zero (K : ι → Matrix n n F)
    (M T : Matrix n n F) (h : (fieldStabilityMatrix K M T).det ≠ 0) :
    Function.Injective (fieldStabilityLinear K M T) := by
  let b := Matrix.stdBasis F n n
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  intro R S hRS
  apply b.repr.injective
  have hv : (fieldStabilityMatrix K M T).mulVec (b.repr R) =
      (fieldStabilityMatrix K M T).mulVec (b.repr S) := by
    change (LinearMap.toMatrix b b (fieldStabilityLinear K M T)).mulVec (b.repr R) =
      (LinearMap.toMatrix b b (fieldStabilityLinear K M T)).mulVec (b.repr S)
    rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, hRS]
  exact Finsupp.ext (fun i => congrFun (hinj hv) i)

end Invertibility

section IntegralEntries
variable {B F n ι : Type*} [CommRing B] [CommRing F] [Algebra B F]
  [Fintype n] [DecidableEq n] [Fintype ι]

omit [DecidableEq n] in
/-- Finite matrix products preserve integrality of all entries. -/
theorem integral_matrix_mul_entries (M T : Matrix n n F)
    (hM : ∀ i j, IsIntegral B (M i j)) (hT : ∀ i j, IsIntegral B (T i j)) :
    ∀ i j, IsIntegral B ((M * T) i j) := by
  intro i j
  exact IsIntegral.sum _ (fun a _ => (hM i a).mul (hT a j))

/-- Stability coordinates are integral polynomial expressions in the entries. -/
theorem integral_fieldStabilityMatrix_entries (K : ι → Matrix n n F)
    (M T : Matrix n n F) (hK : ∀ r i j, IsIntegral B (K r i j))
    (hM : ∀ i j, IsIntegral B (M i j)) (hT : ∀ i j, IsIntegral B (T i j)) :
    ∀ i j, IsIntegral B (fieldStabilityMatrix K M T i j) := by
  intro i j
  let R := Matrix.stdBasisMatrix j.1 j.2 (1 : F)
  have hR : ∀ a b, IsIntegral B (R a b) := by
    intro a b
    dsimp [R, Matrix.stdBasisMatrix]
    split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero
  have hS : ∀ a b, IsIntegral B ((∑ r, K r * R * K r) a b) := by
    intro a b
    simp only [Matrix.sum_apply]
    exact IsIntegral.sum _ (fun r _ => integral_matrix_mul_entries _ _
      (integral_matrix_mul_entries _ _ (hK r) hR) (hK r) a b)
  rw [fieldStabilityMatrix_apply]
  exact (hR _ _).sub (integral_matrix_mul_entries _ _
    (integral_matrix_mul_entries _ _ hM hS) hT _ _)

end IntegralEntries

section Naturality
variable {F G n ι : Type*} [CommRing F] [CommRing G]
  [Fintype n] [DecidableEq n] [Fintype ι]

/-- Stability coordinates commute with every scalar ring homomorphism. -/
theorem map_fieldStabilityMatrix (φ : F →+* G) (K : ι → Matrix n n F)
    (M T : Matrix n n F) :
    (fieldStabilityMatrix K M T).map φ =
      fieldStabilityMatrix (fun r => (K r).map φ) (M.map φ) (T.map φ) := by
  ext i j
  simp only [Matrix.map_apply, fieldStabilityMatrix_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.sum_apply, map_sub, map_sum, map_mul,
    Matrix.stdBasisMatrix, Matrix.of_apply, apply_ite, map_one, map_zero]

end Naturality

section Analytic
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

omit [DecidableEq n] in
/-- Matrix multiplication is analytic in the entrywise matrix topology. -/
theorem analyticAt_matrix_mul {M T : ℂ → Matrix n n ℂ} {z : ℂ}
    (hM : AnalyticAt ℂ M z) (hT : AnalyticAt ℂ T z) :
    AnalyticAt ℂ (fun w => M w * T w) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [Matrix.mul_apply]
  apply Finset.analyticAt_sum
  intro a _
  exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hM i) a).mul
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hT a) j)

/-- The actual stability coordinate matrix varies analytically with its branches. -/
theorem analyticAt_fieldStabilityMatrix (K : ι → Matrix n n ℂ)
    {M T : ℂ → Matrix n n ℂ} {z : ℂ}
    (hM : AnalyticAt ℂ M z) (hT : AnalyticAt ℂ T z) :
    AnalyticAt ℂ (fun w => fieldStabilityMatrix K (M w) (T w)) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [fieldStabilityMatrix_apply]
  have h : AnalyticAt ℂ (fun w => Matrix.stdBasisMatrix j.1 j.2 (1 : ℂ) -
      M w * (∑ r, K r * Matrix.stdBasisMatrix j.1 j.2 1 * K r) * T w) z :=
    analyticAt_const.sub (analyticAt_matrix_mul
      (analyticAt_matrix_mul hM analyticAt_const) hT)
  exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i.1) i.2

end Analytic

section Germs
variable {α n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Taking germs commutes with forming the actual stability matrix. -/
theorem matrixGerm_fieldStabilityMatrix (l : Filter α) (K : ι → Matrix n n ℂ)
    (M T : α → Matrix n n ℂ) :
    fieldStabilityMatrix (fun r => matrixGerm l (fun _ => K r))
      (matrixGerm l M) (matrixGerm l T) =
        matrixGerm l (fun w => fieldStabilityMatrix K (M w) (T w)) := by
  let Kf : ι → Matrix n n (α → ℂ) := fun r i j _ => K r i j
  let Mf : Matrix n n (α → ℂ) := fun i j w => M w i j
  let Tf : Matrix n n (α → ℂ) := fun i j w => T w i j
  change fieldStabilityMatrix (fun r => (Kf r).map (Germ.coeRingHom l))
    (Mf.map (Germ.coeRingHom l)) (Tf.map (Germ.coeRingHom l)) = _
  rw [← map_fieldStabilityMatrix]
  ext i j
  change Germ.ofFun (fieldStabilityMatrix Kf Mf Tf i j) =
    Germ.ofFun (fun w => fieldStabilityMatrix K (M w) (T w) i j)
  congr 1
  funext w
  exact congrArg (fun A => A i j)
    (map_fieldStabilityMatrix (Pi.evalRingHom (fun _ : α => ℂ) w) Kf Mf Tf)

end Germs

section Dyson
variable {k d : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The determinant of the genuine stability operator in matrix coordinates. -/
def Pencil.stabilityDeterminant (L : Pencil k d) (M T : InternalMatrix d) : ℂ :=
  (fieldStabilityMatrix L.K M T).det

/-- Injective pencil stability has nonzero determinant. -/
theorem Pencil.stabilityDeterminant_ne_zero (L : Pencil k d) (M T : InternalMatrix d)
    (h : Function.Injective (L.stability M T)) : L.stabilityDeterminant M T ≠ 0 :=
  fieldStabilityMatrix_det_ne_zero L.K M T h

/-- Determinant nonvanishing recovers injectivity of the actual pencil map. -/
theorem Pencil.stability_injective_of_determinant_ne_zero (L : Pencil k d)
    (M T : InternalMatrix d) (h : L.stabilityDeterminant M T ≠ 0) :
    Function.Injective (L.stability M T) :=
  fieldStabilityMatrix_injective_of_det_ne_zero L.K M T h

/-- The germ determinant agrees with the determinant of the actual analytic
stability operator; no abstract surrogate is used. -/
theorem analytic_stabilityDeterminant_germ (L : Pencil k d) {z : ℂ}
    (M : ℂ → InternalMatrix d) (hM : AnalyticAt ℂ M z) :
    (fieldStabilityMatrix (fun r => (L.K r).map (algebraMap ℂ (MeromorphicGerm z)))
      (analyticMatrixGerm M hM) (analyticMatrixGerm M hM)).det =
    MeromorphicGerm.ofFunction (fun w => L.stabilityDeterminant (M w) (M w))
      (analyticAt_matrix_det (analyticAt_fieldStabilityMatrix L.K hM hM)).meromorphicAt := by
  apply Subtype.ext
  change (meromorphicGermSubring z).subtype
    (fieldStabilityMatrix _ _ _).det = Germ.ofFun _
  rw [RingHom.map_det]
  simp only [RingHom.mapMatrix_apply]
  rw [map_fieldStabilityMatrix]
  change (fieldStabilityMatrix (fun r => matrixGerm (𝓝[≠] z) (fun _ => L.K r))
    (matrixGerm (𝓝[≠] z) M) (matrixGerm (𝓝[≠] z) M)).det = _
  rw [matrixGerm_fieldStabilityMatrix, matrixGerm_det]
  rfl

/-- The same-sign stability determinant is algebraic, as a consequence of the
Dyson equation and stability at one analytic point. -/
theorem analytic_dyson_stabilityDeterminant_algebraic (L : Pencil k d) {z : ℂ}
    (M : ℂ → InternalMatrix d) (hM : AnalyticAt ℂ M z)
    (hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (M w)) * M w = 1)
    (hStable : Function.Injective (L.stability (M z) (M z))) :
    IsAlgebraic (spectralGermField z)
      (MeromorphicGerm.ofFunction (fun w => L.stabilityDeterminant (M w) (M w))
        (analyticAt_matrix_det (analyticAt_fieldStabilityMatrix L.K hM hM)).meromorphicAt) := by
  rw [← analytic_stabilityDeterminant_germ]
  apply IsIntegral.isAlgebraic
  apply IsIntegral.det
  apply integral_fieldStabilityMatrix_entries
  · intro r i j
    exact (isIntegral_algebraMap (R := ℂ) (A := MeromorphicGerm z)).tower_top
      (A := spectralGermField z)
  · exact fun i j => (analytic_dyson_entries_algebraic L M hM hDyson hStable i j).isIntegral
  · exact fun i j => (analytic_dyson_entries_algebraic L M hM hDyson hStable i j).isIntegral

/-- Outside a finite real exceptional set, the analytic same-sign stability
determinant is nonzero on a full vertical strip in the domain. -/
theorem analytic_dyson_stability_exceptional_set (L : Pencil k d) {s : Set ℂ} {z : ℂ}
    (M : ℂ → InternalMatrix d) (hM : AnalyticOnNhd ℂ M s)
    (hs : IsPreconnected s) (hz : z ∈ s)
    (hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (M w)) * M w = 1)
    (hStable : Function.Injective (L.stability (M z) (M z))) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ s, |w.re - E| < δ →
        L.stabilityDeterminant (M w) (M w) ≠ 0 := by
  exact analytic_algebraic_zero_free_vertical_strips
    (fun w => L.stabilityDeterminant (M w) (M w))
    (fun w hw => analyticAt_matrix_det (analyticAt_fieldStabilityMatrix L.K (hM w hw) (hM w hw)))
    hs hz (analytic_dyson_stabilityDeterminant_algebraic L M (hM z hz) hDyson hStable)
    (L.stabilityDeterminant_ne_zero (M z) (M z) hStable)

end Dyson

end PolynomialWigner
