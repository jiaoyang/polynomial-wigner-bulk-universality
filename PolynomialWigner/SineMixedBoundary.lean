import PolynomialWigner.CauchyRatioContinuation
import PolynomialWigner.MixedDiagonalCoefficients
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Exact all-order diagonal mixed derivatives of the alternating Cauchy-ratio
transform. The sine determinant is derived by column multilinearity and actual
analytic differentiation, including removable matching-coordinate poles. -/
noncomputable section
open scoped BigOperators Topology
open Filter Set
namespace PolynomialWigner
open CMS

theorem differentiable_complexSinc : Differentiable ℂ complexSinc := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ∈nhds (0:ℂ))).mpr
    Complex.differentiable_sin.differentiableOn

lemma signed_exponential_difference_entire (z : ℂ) :
    (∑b : Bool,signValue b*Complex.exp (-signValue b*z*Complex.I)) =
      (-2*Complex.I)*complexSinc z*z := by
  by_cases hz : z=0
  · subst z
    simp [Fintype.sum_bool,signValue]
  · have h := signed_exponential_difference hz
    simp only [← mul_div_assoc,← Finset.sum_div] at h
    exact (div_eq_iff hz).mp h

def cauchyOffDiagonalProduct {q : ℕ} (u v : Fin q → ℂ) : ℂ :=
  ∏i,∏j∈Finset.univ.erase i,(u i-v j)

def sineMixedCoefficient {q : ℕ} (u v : Fin q → ℂ) : ℂ :=
  (-2*Complex.I)^q * Matrix.det (fun i j => complexSinc (u i-v j)) *
    cauchyOffDiagonalProduct u v / Matrix.det (polynomialCauchyMatrix u v)

/-- Alternation forces a simple zero in every matching coordinate, and the
remaining factor is explicitly the sine determinant times a regular factor. -/
theorem polynomialCauchyRatio_alternating_factorization {q : ℕ} (u v : Fin q → ℂ) :
    (∑η : Fin q → Bool,(∏j,signValue (η j))*polynomialCauchyRatio η u v) =
      sineMixedCoefficient u v * ∏j,(u j-v j) := by
  classical
  unfold polynomialCauchyRatio
  simp only [← mul_div_assoc,← Finset.sum_div]
  rw [show (∑η : Fin q → Bool,(∏j,signValue (η j))*Matrix.det (exponentialCauchyMatrix η u v)) =
      Matrix.det (fun i j => ∑b : Bool,signValue b*
        (Complex.exp (-signValue b*(u i-v j)*Complex.I)*polynomialCauchyMatrix u v i j)) from
      sum_weighted_column_determinants (fun _ b => signValue b)
        (fun b i j => Complex.exp (-signValue b*(u i-v j)*Complex.I)*polynomialCauchyMatrix u v i j)]
  have hm : (fun i j => ∑b : Bool,signValue b*
        (Complex.exp (-signValue b*(u i-v j)*Complex.I)*polynomialCauchyMatrix u v i j)) =
      fun i j => (∏k,(u i-v k))*((-2*Complex.I)*complexSinc (u i-v j)) := by
    funext i j
    simp only [← mul_assoc,← Finset.sum_mul,signed_exponential_difference_entire,
      polynomialCauchyMatrix]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => u i-v k) (Finset.mem_univ j)]
    ring
  rw [hm]
  have hd := Matrix.det_mul_column (fun i => ∏k,(u i-v k))
    (fun i j => (-2*Complex.I)*complexSinc (u i-v j))
  change Matrix.det (fun i j => (∏k,(u i-v k))*((-2*Complex.I)*complexSinc (u i-v j))) = _ at hd
  rw [hd]
  have hs : (fun i j => (-2*Complex.I)*complexSinc (u i-v j)) =
      (-2*Complex.I) • (fun i j => complexSinc (u i-v j)) := rfl
  rw [hs,Matrix.det_smul,Fintype.card_fin]
  have hp : (∏i,∏j,(u i-v j)) = (∏i,(u i-v i))*cauchyOffDiagonalProduct u v := by
    unfold cauchyOffDiagonalProduct
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact (Finset.mul_prod_erase Finset.univ (fun j => u i-v j) (Finset.mem_univ i)).symm
  rw [hp]
  unfold sineMixedCoefficient
  ring

theorem sineMixedCoefficient_self {q : ℕ} (v : Fin q → ℂ) (hv : Function.Injective v) :
    sineMixedCoefficient v v = (-2*Complex.I)^q * Matrix.det (fun i j => complexSinc (v i-v j)) := by
  have h0 := polynomialCauchyMatrix_self_det_ne_zero v hv
  have hd : Matrix.det (polynomialCauchyMatrix v v)=cauchyOffDiagonalProduct v v := by
    rw [polynomialCauchyMatrix_self v,Matrix.det_diagonal]
    rfl
  rw [sineMixedCoefficient,← hd,mul_div_cancel_right₀ _ h0]

private lemma analyticAt_sine_matrix_det {d q : ℕ}
    (A : Point d → Matrix (Fin q) (Fin q) ℂ) (z : Point d)
    (hA : ∀i j,AnalyticAt ℂ (fun w => A w i j) z) :
    AnalyticAt ℂ (fun w => Matrix.det (A w)) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_prod _ (fun j _ => hA (σ j) j))

lemma analyticAt_polynomialCauchyDeterminant_numerator {q : ℕ} (u v : Fin q → ℂ) :
    AnalyticAt ℂ (fun w => Matrix.det (polynomialCauchyMatrix w v)) u := by
  apply analyticAt_sine_matrix_det
  intro i j
  exact Finset.analyticAt_prod _ (fun k _ =>
    (analyticAt_coord u i).sub analyticAt_const)

lemma analyticAt_sineMixedCoefficient {q : ℕ} (u v : Fin q → ℂ)
    (hu : Matrix.det (polynomialCauchyMatrix u v)≠0) :
    AnalyticAt ℂ (fun w => sineMixedCoefficient w v) u := by
  have hs : AnalyticAt ℂ (fun w => Matrix.det (fun i j => complexSinc (w i-v j))) u := by
    apply analyticAt_sine_matrix_det
    intro i j
    exact (differentiable_complexSinc.analyticAt (u i-v j)).comp
      (f := fun w : Point q => w i-v j) ((analyticAt_coord u i).sub analyticAt_const)
  have hp : AnalyticAt ℂ (fun w => cauchyOffDiagonalProduct w v) u :=
    Finset.analyticAt_prod _ (fun i _ => Finset.analyticAt_prod _ (fun j _ =>
      (analyticAt_coord u i).sub analyticAt_const))
  exact ((analyticAt_const.mul hs).mul hp).div
    (analyticAt_polynomialCauchyDeterminant_numerator u v) hu

/-- The alternating transform has exactly the sine determinant as its full
mixed diagonal coefficient. All derivatives here are actual Fréchet derivatives. -/
theorem alternating_ratio_mixed_diagonal {q : ℕ} (v : Fin q → ℂ)
    (hv : Function.Injective v) :
    iteratedFDeriv ℂ q (fun u => ∑η : Fin q → Bool,
      (∏j,signValue (η j))*polynomialCauchyRatio η u v) v (fun i => Pi.single i 1) =
      (-2*Complex.I)^q * Matrix.det (fun i j => complexSinc (v i-v j)) := by
  simp_rw [polynomialCauchyRatio_alternating_factorization]
  let U : Set (Point q) := {u | Matrix.det (polynomialCauchyMatrix u v)≠0}
  have hU : IsOpen U := isOpen_ne.preimage
    (continuous_iff_continuousAt.mpr (fun u =>
      (analyticAt_polynomialCauchyDeterminant_numerator u v).continuousAt))
  rw [iteratedFDeriv_vanishing_product hU (fun u => sineMixedCoefficient u v)
    (fun u hu => analyticAt_sineMixedCoefficient u v hu) v
    (polynomialCauchyMatrix_self_det_ne_zero v hv),sineMixedCoefficient_self v hv]

/-- Normalizing the genuine alternating mixed derivative gives the article's
sine kernel determinant, including the diagonal value `1 / π`. -/
theorem alternating_ratio_mixed_diagonal_normalized {q : ℕ} (v : Fin q → ℂ)
    (hv : Function.Injective v) :
    (iteratedFDeriv ℂ q (fun u => ∑η : Fin q → Bool,
      (∏j,signValue (η j))*polynomialCauchyRatio η u v) v (fun i => Pi.single i 1)) /
        (-2*(Real.pi:ℂ)*Complex.I)^q = Matrix.det (fun i j => complexSineKernel (v i) (v j)) := by
  rw [alternating_ratio_mixed_diagonal v hv]
  have hm : (fun i j => complexSineKernel (v i) (v j)) =
      (Real.pi:ℂ)⁻¹ • (fun i j => complexSinc (v i-v j)) := by
    ext i j
    simp [complexSineKernel,div_eq_mul_inv,mul_comm]
  rw [hm,Matrix.det_smul,Fintype.card_fin]
  have hpi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (-2*Complex.I:ℂ)≠0 := by simp
  rw [show (-2*(Real.pi:ℂ)*Complex.I) = (-2*Complex.I)*(Real.pi:ℂ) by ring,
    mul_pow,inv_pow]
  field_simp
  rw [show -(2*Complex.I*(Real.pi:ℂ)) = (-2)*Complex.I*(Real.pi:ℂ) by ring,mul_pow,mul_pow]
  ring

end PolynomialWigner
