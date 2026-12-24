import PolynomialWigner.OrdinaryRectangleBootstrap

/-! Explicit numerical conditions for the proved finite-size bootstrap. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {P : Pencil k d} {D : DysonData P} {E : ℝ}

 def ordinaryHeight (γ : ℝ) (N : ℕ) : ℝ := ((N+1:ℕ):ℝ)^(γ/16)
 def ordinaryLowerHeight (γ : ℝ) (N : ℕ) : ℝ := ((N+1:ℕ):ℝ)^(γ-1)
 def ordinaryCoefficient (γ : ℝ) (N : ℕ) : ℝ := ((N+1:ℕ):ℝ)^(γ/256)
 def ordinaryRadius (γ c : ℝ) (N : ℕ) : ℝ := c*((N+1:ℕ):ℝ)^(-(γ/16))
 def ordinaryMesh (N : ℕ) : ℕ := (N+1)^6

/-- Every field is a scalar inequality in fixed deterministic constants and
powers of the physical size. No probabilistic or local-law assertion is stored. -/
structure OrdinaryBootstrapNumerics (R : RegularRectangleControl D E)
    (γ rmean c : ℝ) (N : ℕ) : Prop where
  lower_pos : 0<ordinaryLowerHeight γ N
  height_one : 1≤ordinaryHeight γ N
  lower_le_height : ordinaryLowerHeight γ N≤ordinaryHeight γ N
  coefficient_nonneg : 0≤ordinaryCoefficient γ N
  coefficient_le_height : ordinaryCoefficient γ N≤ordinaryHeight γ N
  radius_nonneg : 0≤ordinaryRadius γ c N
  radius_le_one : ordinaryRadius γ c N≤1
  mean_small : (R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖)*rmean≤1/2
  diagonal_small : (d+1:ℝ)^2*R.bound*(‖P.varianceCLM‖*rmean+
    P.highDysonScale ((N+1:ℕ):ℝ) (R.pencilConstant*ordinaryHeight γ N) (ordinaryCoefficient γ N))≤1/2
  initial_small : P.highErrorScale ((N+1:ℕ):ℝ) (R.pencilConstant*ordinaryHeight γ N)
    R.bound R.bound (ordinaryCoefficient γ N)≤ordinaryRadius γ c N
  inverse_small : (d+1:ℝ)^2*ordinaryRadius γ c N*(R.inverseConstant*ordinaryHeight γ N)≤1/2
  branch_small : (R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖)*ordinaryRadius γ c N≤1/2
  total_small : P.branchErrorScale ((N+1:ℕ):ℝ) (ordinaryLowerHeight γ N) R.bound R.bound
    (ordinaryRadius γ c N) (R.inverseConstant*ordinaryHeight γ N) (ordinaryCoefficient γ N)+
    rectangleLipschitzScale ((N+1:ℕ):ℝ) (ordinaryLowerHeight γ N) (ordinaryCoefficient γ N) R.lipschitz*
      (2*R.width/(ordinaryMesh N:ℝ)+(ordinaryHeight γ N-ordinaryLowerHeight γ N)/(ordinaryMesh N:ℝ))≤
        ordinaryRadius γ c N

end PolynomialWigner
