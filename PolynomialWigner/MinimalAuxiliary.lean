import PolynomialWigner.ReciprocalSeries
import Mathlib.Data.Matrix.Kronecker

/-! The complementary block of the minimal reciprocal descriptor remains
jointly nilpotent, hence has an explicit finite geometric inverse. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Projection along a normalized input vector onto the output kernel. -/
def descriptorKernelProjection (b : V) (c : V →ₗ[𝕜] 𝕜) : Module.End 𝕜 V :=
  LinearMap.id - c.smulRight b

@[simp] theorem descriptorKernelProjection_apply (b : V) (c : V →ₗ[𝕜] 𝕜) (x : V) :
    descriptorKernelProjection b c x = x - c x • b := rfl

theorem descriptorKernelProjection_mem (b : V) (c : V →ₗ[𝕜] 𝕜) (hb : c b = 1) (x : V) :
    descriptorKernelProjection b c x ∈ LinearMap.ker c := by
  simp [LinearMap.mem_ker, descriptorKernelProjection_apply, hb]

theorem descriptorKernelProjection_of_mem (b : V) (c : V →ₗ[𝕜] 𝕜)
    (x : V) (hx : x ∈ LinearMap.ker c) : descriptorKernelProjection b c x = x := by
  have hcx : c x = 0 := hx
  simp [hcx]

theorem map_descriptorKernelProjection (N : Module.End 𝕜 V) (b : V)
    (c : V →ₗ[𝕜] 𝕜) (hN : N b = 0) (x : V) :
    N (descriptorKernelProjection b c x) = N x := by
  simp [descriptorKernelProjection_apply, hN]

/-- The state tuple compressed to the complementary output kernel. -/
def descriptorAuxiliaryTuple (N : ι → Module.End 𝕜 V) (b : V)
    (c : V →ₗ[𝕜] 𝕜) (hb : c b = 1) (r : ι) : Module.End 𝕜 (LinearMap.ker c) where
  toFun x := ⟨descriptorKernelProjection b c (N r x), descriptorKernelProjection_mem b c hb _⟩
  map_add' := by intro x y; apply Subtype.ext; simp [add_smul, sub_add_sub_comm]
  map_smul' := by intro a x; apply Subtype.ext; simp

@[simp] theorem descriptorAuxiliaryTuple_apply (N : ι → Module.End 𝕜 V) (b : V)
    (c : V →ₗ[𝕜] 𝕜) (hb : c b = 1) (r : ι) (x : LinearMap.ker c) :
    (descriptorAuxiliaryTuple N b c hb r x : V) = descriptorKernelProjection b c (N r x) := rfl

/-- Intermediate projections disappear because every original state operator
annihilates the distinguished input vector. -/
theorem descriptorAuxiliaryTuple_word (N : ι → Module.End 𝕜 V) (b : V)
    (c : V →ₗ[𝕜] 𝕜) (hb : c b = 1) (hN : ∀ r, N r b = 0)
    (w : List ι) (x : LinearMap.ker c) :
    (wordProduct (descriptorAuxiliaryTuple N b c hb) w x : V) =
      descriptorKernelProjection b c (wordProduct N w x) := by
  induction w with
  | nil =>
    simpa [wordProduct] using (descriptorKernelProjection_of_mem b c x x.property).symm
  | cons r w ih =>
    simp only [wordProduct, List.map_cons, List.prod_cons, Module.End.mul_apply] at ih ⊢
    rw [descriptorAuxiliaryTuple_apply, ih, map_descriptorKernelProjection _ b c (hN r)]

/-- Joint nilpotency survives passage to the actual auxiliary state space. -/
theorem descriptorAuxiliaryTuple_jointlyNilpotent (N : ι → Module.End 𝕜 V) (b : V)
    (c : V →ₗ[𝕜] 𝕜) (hb : c b = 1) (hN : ∀ r, N r b = 0)
    (n : ℕ) (hn : JointlyNilpotentAt N n) :
    JointlyNilpotentAt (descriptorAuxiliaryTuple N b c hb) n := by
  intro w hw
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [descriptorAuxiliaryTuple_word N b c hb hN, hn w hw]
  simp

section RingSum
variable {R : Type*} [Ring R] [Fintype ι]

/-- Expanding powers of a sum only requires joint nilpotency, not commutativity. -/
theorem left_mul_sum_pow_eq_zero (A : ι → R) (n : ℕ) :
    ∀ b : R, (∀ w : List ι, w.length = n → b * wordProduct A w = 0) →
      b * (∑ r, A r) ^ n = 0 := by
  induction n with
  | zero =>
    intro b hb
    have hz := hb [] rfl
    simpa [wordProduct] using hz
  | succ n ih =>
    intro b hb
    rw [pow_succ', ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro r _
    apply ih (b * A r)
    intro w hw
    simpa [wordProduct, mul_assoc] using hb (r :: w) (by simp [hw])

theorem sum_pow_eq_zero_of_jointlyNilpotent (A : ι → R) (n : ℕ)
    (hn : JointlyNilpotentAt A n) : (∑ r, A r) ^ n = 0 := by
  simpa using left_mul_sum_pow_eq_zero A n 1 (by simpa using hn)

end RingSum

/-- Complex scalar substitutions in the auxiliary tuple have an explicit
finite polynomial inverse. -/
theorem descriptorAuxiliaryTuple_scalar_inverse [Fintype ι]
    (N : ι → Module.End 𝕜 V) (b : V) (c : V →ₗ[𝕜] 𝕜)
    (hb : c b = 1) (hN : ∀ r, N r b = 0) (n : ℕ) (hn : JointlyNilpotentAt N n)
    (a : ι → 𝕜) :
    let T := ∑ r, a r • descriptorAuxiliaryTuple N b c hb r
    (1 - T) * finiteGeometricSum T n = 1 ∧
      finiteGeometricSum T n * (1 - T) = 1 := by
  intro T
  have hw (w : List ι) :
      wordProduct (fun r => a r • descriptorAuxiliaryTuple N b c hb r) w =
        (w.map a).prod • wordProduct (descriptorAuxiliaryTuple N b c hb) w := by
    induction w with
    | nil => simp [wordProduct]
    | cons r w ih =>
      simp only [wordProduct, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hn' : JointlyNilpotentAt (fun r => a r • descriptorAuxiliaryTuple N b c hb r) n := by
    intro w hwlen
    rw [hw, descriptorAuxiliaryTuple_jointlyNilpotent N b c hb hN n hn w hwlen, smul_zero]
  exact nilpotent_stability_inverse T n (sum_pow_eq_zero_of_jointlyNilpotent _ n hn')

/-- Rank-one feedback vanishes on the complementary output kernel. Thus the
compressed reciprocal tuple is exactly the compressed nilpotent FM tuple. -/
theorem descriptorAuxiliaryTuple_feedback (N : ι → Module.End 𝕜 V) (u : ι → V)
    (b : V) (c : V →ₗ[𝕜] 𝕜) (hb : c b = 1) :
    descriptorAuxiliaryTuple (fun r => N r + c.smulRight (u r)) b c hb =
      descriptorAuxiliaryTuple N b c hb := by
  funext r
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : c x = 0 := x.property
  simp [descriptorAuxiliaryTuple, hx]

/-- Joint nilpotency is unchanged by a choice of coordinates. -/
theorem jointlyNilpotent_toMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : ι → Module.End 𝕜 V) (B : Basis κ 𝕜 V) (n : ℕ) (hn : JointlyNilpotentAt A n) :
    JointlyNilpotentAt (fun r => LinearMap.toMatrix B B (A r)) n := by
  intro w hw
  have he := congrArg (LinearMap.toMatrixAlgEquiv B) (hn w hw)
  simpa [wordProduct, map_list_prod, List.map_map, Function.comp_def] using he

/-- Matrix substitutions preserve joint nilpotency: the physical matrix factors
remain ordered, while the internal word factor vanishes. -/
theorem jointlyNilpotent_kronecker {κ η : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (A : ι → Matrix κ κ ℂ) (X : ι → Matrix η η ℂ) (n : ℕ)
    (hn : JointlyNilpotentAt A n) :
    JointlyNilpotentAt (fun r => Matrix.kronecker (A r) (X r)) n := by
  have hw (w : List ι) :
      wordProduct (fun r => Matrix.kronecker (A r) (X r)) w =
        Matrix.kronecker (wordProduct A w) (wordProduct X w) := by
    induction w with
    | nil => simp [wordProduct, Matrix.one_kronecker_one]
    | cons r w ih =>
      simp only [wordProduct, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
      exact (Matrix.mul_kronecker_mul _ _ _ _).symm
  intro w hlen
  rw [hw, hn w hlen]
  exact Matrix.zero_kronecker _

/-- The auxiliary inverse is one fixed finite matrix polynomial for every size
and every noncommuting matrix substitution. -/
theorem descriptorAuxiliaryTuple_matrix_inverse [Fintype ι]
    {W κ η : Type*} [AddCommGroup W] [Module ℂ W]
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (N : ι → Module.End ℂ W) (b : W) (c : W →ₗ[ℂ] ℂ)
    (hb : c b = 1) (hN : ∀ r, N r b = 0) (n : ℕ) (hn : JointlyNilpotentAt N n)
    (B : Basis κ ℂ (LinearMap.ker c)) (X : ι → Matrix η η ℂ) :
    let T := ∑ r, Matrix.kronecker (LinearMap.toMatrix B B (descriptorAuxiliaryTuple N b c hb r)) (X r)
    (1 - T) * finiteGeometricSum T n = 1 ∧
      finiteGeometricSum T n * (1 - T) = 1 := by
  intro T
  have ha := descriptorAuxiliaryTuple_jointlyNilpotent N b c hb hN n hn
  have hm := jointlyNilpotent_toMatrix _ B n ha
  have hk := jointlyNilpotent_kronecker _ X n hm
  have ht : T ^ n = 0 := sum_pow_eq_zero_of_jointlyNilpotent _ n hk
  exact ⟨finiteGeometricSum_left_inverse ht, finiteGeometricSum_right_inverse ht⟩

end PolynomialWigner
