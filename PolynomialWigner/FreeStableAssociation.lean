import PolynomialWigner.FreeBertiniFactors
import Mathlib.Data.Matrix.Notation

/-! Explicit invertible two-by-two operations implement the factor-swapping
stable association used in free Bertini.  Finiteness of stable-association
classes is a separate theorem and is not postulated here. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace PolynomialWigner

section Ring
variable {R : Type*} [Ring R]

def stableDiagonal (p : R) : Matrix (Fin 2) (Fin 2) R := !![p,0;0,1]

def upperShearUnit (a : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1,a;0,1]
  inv := !![1,-a;0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def lowerShearUnit (a : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1,0;a,1]
  inv := !![1,0;-a,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def swapCoordinatesUnit : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def diagonalUnit (u : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := stableDiagonal (u:R)
  inv := stableDiagonal (↑u⁻¹:R)
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [stableDiagonal,Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [stableDiagonal,Matrix.mul_apply,Fin.sum_univ_two]

/-- Stable association is actual equivalence after adjoining a scalar unit
block, with genuine invertible matrices on both sides. -/
def FreeStableAssociated (p q : R) : Prop :=
  ∃ U V : (Matrix (Fin 2) (Fin 2) R)ˣ,
    stableDiagonal q = U.val * stableDiagonal p * V.val

theorem FreeStableAssociated.refl (p : R) : FreeStableAssociated p p :=
  ⟨1,1,by simp⟩

theorem FreeStableAssociated.symm {p q : R} (h : FreeStableAssociated p q) :
    FreeStableAssociated q p := by
  obtain ⟨U,V,h⟩ := h
  refine ⟨U⁻¹,V⁻¹,?_⟩
  rw [h]
  simp only [← mul_assoc,Units.inv_val,Units.inv_mul,one_mul]
  rw [mul_assoc,Units.mul_inv,mul_one]

theorem FreeStableAssociated.trans {p q r : R}
    (h : FreeStableAssociated p q) (h' : FreeStableAssociated q r) : FreeStableAssociated p r := by
  obtain ⟨U,V,h⟩ := h
  obtain ⟨U',V',h'⟩ := h'
  refine ⟨U'*U,V*V',?_⟩
  rw [h',h]
  simp [mul_assoc]

theorem freeStableAssociated_unit_mul (p : R) (u : Rˣ) :
    FreeStableAssociated p ((u:R)*p) := by
  refine ⟨diagonalUnit u,1,?_⟩
  simp only [Units.val_one,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalUnit,stableDiagonal,Matrix.mul_apply,Fin.sum_univ_two]

/-- Explicit elementary matrices witness stable association of `1+ab` and
`1+ba`, over an arbitrary noncommutative ring. -/
theorem freeStableAssociated_one_add_mul (a b : R) :
    FreeStableAssociated (1+a*b) (1+b*a) := by
  refine ⟨swapCoordinatesUnit*lowerShearUnit b*upperShearUnit a,
    lowerShearUnit (-b)*upperShearUnit (-a)*swapCoordinatesUnit,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stableDiagonal,swapCoordinatesUnit,upperShearUnit,lowerShearUnit,
      Matrix.mul_apply,Fin.sum_univ_two] <;> noncomm_ring

/-- A central invertible constant permits the same swap at every nonzero
scalar level. -/
theorem freeStableAssociated_central_unit_add_mul (a b : R) (u : Rˣ)
    (hcomm : Commute (u:R) b) :
    FreeStableAssociated ((u:R)+a*b) ((u:R)+b*a) := by
  let a₀ := (↑u⁻¹:R)*a
  have hp : (u:R)*(1+a₀*b) = (u:R)+a*b := by
    simp only [mul_add,mul_one,a₀,← mul_assoc,Units.mul_inv,one_mul]
  have hba : (u:R)*(b*((↑u⁻¹:R)*a))=b*a := by
    rw [← mul_assoc,hcomm.eq,mul_assoc,← mul_assoc (u:R) (↑u⁻¹:R) a,
      Units.mul_inv,one_mul]
  have hq : (u:R)*(1+b*a₀) = (u:R)+b*a := by
    simp only [mul_add,mul_one,a₀,hba]
  have hfirst := (freeStableAssociated_unit_mul (1+a₀*b) u).symm
  rw [hp] at hfirst
  have hlast := freeStableAssociated_unit_mul (1+b*a₀) u
  rw [hq] at hlast
  exact hfirst.trans ((freeStableAssociated_one_add_mul a₀ b).trans hlast)

end Ring

/-- The exact stable association used in free Bertini's proof is supplied by
explicit invertible matrices over the actual free polynomial algebra. -/
theorem scalar_level_factor_stableAssociated {k : ℕ}
    (p a b : NCPolynomial k) (z : ℂ) (hz : z ≠ 0)
    (h : p-algebraMap ℂ (NCPolynomial k) z=a*b) :
    FreeStableAssociated p (b*a+algebraMap ℂ (NCPolynomial k) z) := by
  let u : (NCPolynomial k)ˣ := Units.map (algebraMap ℂ (NCPolynomial k)) (Units.mk0 z hz)
  have hu : (u:NCPolynomial k)=algebraMap ℂ (NCPolynomial k) z := rfl
  have hh := freeStableAssociated_central_unit_add_mul a b u
    (show Commute (u:NCPolynomial k) b from Algebra.commutes z b)
  rw [hu,add_comm _ (a*b),add_comm _ (b*a)] at hh
  rwa [← sub_eq_iff_eq_add.mp h] at hh

end PolynomialWigner
