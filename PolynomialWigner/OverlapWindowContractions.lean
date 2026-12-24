import PolynomialWigner.WeightedSpectralWindow
import PolynomialWigner.OverlapCoefficientRows

/-! Finite spectral-window allocation for the literal coefficients of the
transpose and interaction contractions, equations (4.43)--(4.49). -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {α : Type*} [Fintype α] [DecidableEq α] {N k : ℕ}

/-- `false` is the transpose channel, and `true` is the interaction channel. -/
def overlapContractionCoefficient (K : Fin k → Matrix α α ℂ)
    (V : Matrix (α×Fin N) (Fin N) ℂ) (reverse : Bool) (i j : Fin N) : ℂ :=
  Matrix.trace (varianceMap K (physicalOverlap V i j)*
    if reverse then physicalOverlap V j i else physicalOverlap V i j)

/-- Both actual contraction channels satisfy the same finite-window error
bound. The global row and column estimates are consequences of the lift's
operator bound; the inner errors are consequences of the simultaneous
mesoscopic overlap maximum. -/
theorem overlapContractionCoefficient_window_bound
    (K : Fin k → Matrix α α ℂ) (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α×Fin N) (Fin N) ℂ) (P : Matrix α α ℂ) (a₀ : α)
    (b : Fin k → ℝ) (v : ℝ) (hb : ∀r,0≤b r) (hv : 0≤v)
    (hK : ∀r,L2ActionBound (K r) (b r)) (hV : L2ActionBound V v)
    (reverse : Bool) (f g : Fin N → ℂ) (Ftail Gtail : ℝ)
    (hF : 0≤Ftail) (hG : 0≤Gtail)
    (hftail : ∀ i, η< |x i| → ‖f i‖≤Ftail)
    (hgtail : ∀ i, η< |x i| → ‖g i‖≤Gtail) :
    let ε : ℝ := mesoscopicOverlapMaximum x η V P a₀
    let C := (∑r,b r^2)*(Fintype.card α:ℝ)*v^4
    let c₀ := Matrix.trace (varianceMap K P*P)/(P a₀ a₀)^2
    ‖weightedSpectralKernel (overlapContractionCoefficient K V reverse) f g-
      c₀*∑i,f i*g i‖≤
      varianceTraceBound K*ε*(ε+2*‖(P a₀ a₀)⁻¹ • P‖)*(∑i,‖f i‖*‖g i‖)+
      varianceTraceBound K*ε^2*(∑i,‖f i‖)*(∑j,‖g j‖)+
      (C+‖c₀‖)*(Ftail*(∑j,‖g j‖)+Gtail*(∑i,‖f i‖)) := by
  dsimp only
  apply weightedSpectralKernel_centered_window_max_bound _ _ f g
    (Finset.univ.filter fun i => |x i|≤η)
  · positivity
  · exact mul_nonneg (mul_nonneg (varianceTraceBound_nonneg K) (NNReal.coe_nonneg _))
      (add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)))
  · exact mul_nonneg (varianceTraceBound_nonneg K) (sq_nonneg _)
  · exact hF
  · exact hG
  · intro i
    have h := actual_overlap_coefficient_rows K V b v hb hv hK hV i
    cases reverse
    · simpa [overlapContractionCoefficient] using h.1
    · simpa [overlapContractionCoefficient] using h.2
  · intro j
    have h := actual_overlap_coefficient_columns K V b v hb hv hK hV j
    cases reverse
    · simpa [overlapContractionCoefficient] using h.1
    · simpa [overlapContractionCoefficient] using h.2
  · intro i hi
    simpa [overlapContractionCoefficient] using
      overlap_diagonal_coefficient_approximation K x η V P a₀ i (Finset.mem_filter.mp hi).2
  · intro i hi j hj hij
    have h := overlap_offdiagonal_coefficients_bound K x η V P a₀ i j hij
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    cases reverse
    · simpa [overlapContractionCoefficient] using h.1
    · simpa [overlapContractionCoefficient] using h.2
  · intro i hi
    exact hftail i (lt_of_not_ge (by simpa using hi))
  · intro i hi
    exact hgtail i (lt_of_not_ge (by simpa using hi))

end PolynomialWigner
