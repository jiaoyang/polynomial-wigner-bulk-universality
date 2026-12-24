import PolynomialWigner.FockSpace

/-! Right annihilation realizes free differentiation as an actual commutator
with the rank-one vacuum projection.  This gives resolvent integration by parts
without passing from polynomials through a formal power series. -/
noncomputable section
open scoped InnerProduct InnerProductSpace ENNReal BigOperators
set_option maxHeartbeats 800000
namespace PolynomialWigner.Fock
variable {k : ℕ}

/-- Suffixing is the right-hand analogue of left creation. -/
theorem suffix_orthogonal (r : Fin k) :
    OrthogonalFamily ℂ (fun _ : List (Fin k) => ℂ)
      (fun w => wordEmbedding (w ++ [r])) := by
  intro w v hwv a b
  rw [wordEmbedding_apply, wordEmbedding_apply, lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply, hwv, Ne.symm hwv]

def rightCreation (r : Fin k) : Operator k :=
  (suffix_orthogonal r).linearIsometry.toContinuousLinearMap

@[simp] theorem rightCreation_single (r : Fin k) (w : List (Fin k)) (a : ℂ) :
    rightCreation r (lp.single 2 w a) = lp.single 2 (w ++ [r]) a :=
  (suffix_orthogonal r).linearIsometry_apply_single a

def rightAnnihilation (r : Fin k) : Operator k := (rightCreation r)†

@[simp] theorem rightAnnihilation_apply (r : Fin k) (f : Space k) (w : List (Fin k)) :
    rightAnnihilation r f w = f (w ++ [r]) := by
  have h := (rightCreation r).adjoint_inner_right (lp.single 2 w 1) f
  simpa [rightAnnihilation, lp.inner_single_left] using h

@[simp] theorem rightAnnihilation_vacuum (r : Fin k) :
    rightAnnihilation r (vacuum k) = 0 := by
  ext w
  simp [vacuum, lp.single_apply, Pi.single_apply]

/-- The orthogonal projection onto the vacuum line. -/
def vacuumProjection : Operator k := (coefficient []).smulRight (vacuum k)

@[simp] theorem vacuumProjection_apply (f : Space k) :
    vacuumProjection f = f [] • vacuum k := by simp [vacuumProjection]

@[simp] theorem vacuumProjection_apply_word (f : Space k) (w : List (Fin k)) :
    vacuumProjection f w = if w = [] then f [] else 0 := by
  simp [vacuumProjection_apply, vacuum, lp.single_apply, Pi.single_apply]

/-- Left creation and right annihilation commute except at the vacuum. -/
theorem rightAnnihilation_mul_creation (r s : Fin k) :
    rightAnnihilation r * creation s = creation s * rightAnnihilation r +
      if r = s then vacuumProjection else 0 := by
  apply ContinuousLinearMap.ext
  intro f
  ext w
  by_cases hrs : r = s
  · subst s
    cases w with
    | nil => simp [ContinuousLinearMap.mul_apply, vacuum]
    | cons t w => simp [ContinuousLinearMap.mul_apply, vacuum]
  · cases w with
    | nil => simp [ContinuousLinearMap.mul_apply, vacuum, hrs, Ne.symm hrs]
    | cons t w => simp [ContinuousLinearMap.mul_apply, vacuum, hrs]

/-- Left and right annihilations commute on the full Hilbert space. -/
theorem rightAnnihilation_mul_annihilation (r s : Fin k) :
    rightAnnihilation r * annihilation s = annihilation s * rightAnnihilation r := by
  apply ContinuousLinearMap.ext
  intro f
  ext w
  simp [ContinuousLinearMap.mul_apply]

/-- The concrete free difference quotient identity. -/
theorem rightAnnihilation_mul_semicircular (r s : Fin k) :
    rightAnnihilation r * semicircular s = semicircular s * rightAnnihilation r +
      if r = s then vacuumProjection else 0 := by
  simp only [semicircular, mul_add, add_mul, rightAnnihilation_mul_creation,
    rightAnnihilation_mul_annihilation]
  abel

/-- Compression of a vacuum projection factorizes into scalar expectations. -/
theorem expectation_vacuum_sandwich (A B : Operator k) :
    expectation (A * vacuumProjection * B) = expectation A * expectation B := by
  simp [expectation_apply, ContinuousLinearMap.mul_apply, mul_comm]

@[simp] theorem expectation_mul_rightAnnihilation (A : Operator k) (r : Fin k) :
    expectation (A * rightAnnihilation r) = 0 := by
  simp [ContinuousLinearMap.mul_apply]

/-- At the left vacuum, right annihilation and the semicircular operator agree. -/
theorem expectation_rightAnnihilation_mul (A : Operator k) (r : Fin k) :
    expectation (rightAnnihilation r * A) = expectation (semicircular r * A) := by
  simp [ContinuousLinearMap.mul_apply, semicircular]

end PolynomialWigner.Fock
