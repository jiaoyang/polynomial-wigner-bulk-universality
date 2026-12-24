import PolynomialWigner.PolynomialSchurNorm
import PolynomialWigner.PolynomialSchurSpectralBasis

/-! Lemma 2.10(vi), in quadratic form. The signed coefficient is 1/η,
so in the lower half-plane the positive form is minus the imaginary part. -/
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {m n : Type*} [Fintype m] [Fintype n]

def energy (x : m → ℂ) : ℝ := ∑ i, ‖x i‖^2

theorem gramEnergy (A : Matrix n m ℂ) (x : m → ℂ) :
    (star x ⬝ᵥ (Aᴴ*A) *ᵥ x).re = energy (A *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, energy]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem energyAdd (x y : m → ℂ) :
    energy (x+y) ≤ 2 * (energy x + energy y) := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]

def WardOrder (G B : Matrix m m ℂ) (η C : ℝ) : Prop :=
  ∀ x : m → ℂ, 0 ≤ (star x ⬝ᵥ B *ᵥ x).re / η ∧
    energy (G *ᵥ x) ≤ C * energy x + C / η * (star x ⬝ᵥ B *ᵥ x).re

variable [DecidableEq n] [DecidableEq m]

theorem wardOrderOfFactor (D J G B : Matrix m m ℂ) (V : Matrix m n ℂ)
    (A : Matrix n m ℂ) {η C : ℝ} (hη : η ≠ 0)
    (hG : G = D + V*A) (hJ : J*D=0) (hV : Vᴴ*J*V=1)
    (hD : Dᴴ=D) (hDJ : D*J=0) (hB : B = (η : ℂ) • (Gᴴ*J*G))
    (hd : 2 * ‖D‖^2 ≤ C) (hv : 2 * ‖V‖^2 ≤ C) :
    WardOrder G B η C := by
  have hg : Gᴴ*J*G = Aᴴ*A := by
    rw [hG,conjTranspose_add,conjTranspose_mul,hD,add_mul,hDJ,zero_add,mul_add,
      mul_assoc _ J D,hJ,mul_zero,zero_add,← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ Vᴴ J,
      Matrix.mul_assoc Aᴴ _ V,hV,Matrix.mul_one]
  intro x
  have he : (star x ⬝ᵥ B *ᵥ x).re / η = energy (A *ᵥ x) := by
    rw [hB,hg,smul_mulVec_assoc,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul,gramEnergy,
      mul_div_cancel_left₀ _ hη]
  have hn : ∀ y : m → ℂ, 0 ≤ energy y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ energy (A *ᵥ x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · exact he.symm ▸ ha
  rw [div_mul_eq_mul_div, mul_div_assoc,he,hG,add_mulVec,← mulVec_mulVec]
  apply (energyAdd _ _).trans
  rw [mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (l2ActionBound_opNorm D x) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd (hn x))
  · exact (mul_le_mul_of_nonneg_left (l2ActionBound_opNorm V (A *ᵥ x)) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hv ha)

end PolynomialWigner.Paper45
