import PolynomialWigner.WignerTruncationCoupling
import PolynomialWigner.GrowingMomentOrder

/-! The deterministic comparison dimension for shrinking-truncation moments. -/
noncomputable section
namespace PolynomialWigner

 def gaussianComparisonDimension (C : ℝ) (N : ℕ) : ℕ :=
  ⌈C*Real.sqrt (N:ℝ)⌉₊+Nat.sqrt N+1

 theorem quarterEntryCutoff_sq (N : ℕ) :
    (quarterEntryCutoff N)^2=(Real.sqrt (N:ℝ))⁻¹ := by
  rw [quarterEntryCutoff,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]

 theorem dimension_mul_quarterEntryCutoff_sq {N : ℕ} (hN : 0<N) :
    (N:ℝ)*(quarterEntryCutoff N)^2=Real.sqrt (N:ℝ) := by
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rw [quarterEntryCutoff_sq,←div_eq_mul_inv]
  apply (div_eq_iff hs.ne').mpr
  rw [←sq,Real.sq_sqrt (Nat.cast_nonneg N)]

 theorem gaussianComparisonDimension_gt (C : ℝ) {N m : ℕ} (hm : m≤Nat.sqrt N) :
    m<gaussianComparisonDimension C N := by unfold gaussianComparisonDimension; omega

 theorem gaussianComparisonDimension_scale {C : ℝ} {N m : ℕ} (hN : 0<N)
    (hm : m≤Nat.sqrt N) :
    (N:ℝ)*(C/((N:ℝ)*(quarterEntryCutoff N)^2))≤
      (gaussianComparisonDimension C N-m:ℕ) := by
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have he : (N:ℝ)*(C/((N:ℝ)*(quarterEntryCutoff N)^2))=C*Real.sqrt (N:ℝ) := by
    rw [dimension_mul_quarterEntryCutoff_sq hN]
    apply (div_eq_iff hs.ne').mp
    field_simp
  rw [he]
  apply (Nat.le_ceil (C*Real.sqrt (N:ℝ))).trans
  exact_mod_cast (show ⌈C*Real.sqrt (N:ℝ)⌉₊≤gaussianComparisonDimension C N-m by
    unfold gaussianComparisonDimension; omega)

 theorem gaussianComparisonDimension_le {C : ℝ} (hC : 0≤C) {N : ℕ} (hN : 1≤N) :
    (gaussianComparisonDimension C N:ℝ)≤(C+3)*Real.sqrt (N:ℝ) := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hs : 1≤Real.sqrt (N:ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn
  have hc := (Nat.ceil_lt_add_one (mul_nonneg hC (Real.sqrt_nonneg (N:ℝ)))).le
  have ht : (Nat.sqrt N:ℝ)≤Real.sqrt (N:ℝ) := Real.nat_sqrt_le_real_sqrt
  dsimp [gaussianComparisonDimension]
  push_cast
  nlinarith

 theorem gaussianComparisonDimension_moment_constant {C : ℝ} (hC : 0≤C)
    {N : ℕ} (hN : 1≤N) :
    (4*quarterEntryCutoff N)^2*(gaussianComparisonDimension C N:ℝ)*(6400*Real.exp 1)≤
      (16*(C+3))*(6400*Real.exp 1) := by
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<N by omega))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ = 16*(quarterEntryCutoff N)^2*(gaussianComparisonDimension C N:ℝ) := by ring
    _ ≤ 16*(quarterEntryCutoff N)^2*((C+3)*Real.sqrt (N:ℝ)) :=
      mul_le_mul_of_nonneg_left (gaussianComparisonDimension_le hC hN) (by positivity)
    _ = _ := by rw [quarterEntryCutoff_sq]; field_simp; ring

end PolynomialWigner
