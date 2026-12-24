import PolynomialWigner.CenteredColoredWalks

/-! Exact cancellation of the ambient-dimension powers in the centered
multiwalk count. -/
noncomputable section
namespace PolynomialWigner

 theorem centeredTrace_scaling_identity (N q n : ℕ) (hN : 0<N) (B : ℝ) :
    ((N:ℝ)⁻¹)^(2*q)*
      (((N:ℝ)^(q*(n+1))*(q*(n+1):ℝ)^(2*q*(n+1))) *
        (2*(B*(Real.sqrt N)⁻¹)^n)^(2*q))=
    ((q*(n+1):ℝ)^(2*q*(n+1))*2^(2*q)*B^(2*q*n))*((N:ℝ)⁻¹)^q := by
  have hn : (N:ℝ)≠0 := by positivity
  have hs : (Real.sqrt (N:ℝ))^(n*(2*q))=(N:ℝ)^(q*n) := by
    calc
      _ = ((Real.sqrt (N:ℝ))^2)^(q*n) := by rw [←pow_mul]; congr 1; ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hf : (2*(B*(Real.sqrt N)⁻¹)^n)^(2*q)=
      2^(2*q)*(B^(2*q*n)*((N:ℝ)⁻¹)^(q*n)) := by
    rw [mul_pow,←pow_mul,mul_pow,inv_pow,hs,←inv_pow]
    congr 2
    ring
  rw [hf]
  have he : q*(n+1)=q*n+q := by ring
  rw [he,pow_add]
  rw [show 2*q=q+q by omega,pow_add]
  have hc : ((N:ℝ)⁻¹)^(q*n)*(N:ℝ)^(q*n)=1 := by
    rw [←mul_pow,inv_mul_cancel₀ hn,one_pow]
  have hc' : ((N:ℝ)⁻¹)^q*(N:ℝ)^q=1 := by
    rw [←mul_pow,inv_mul_cancel₀ hn,one_pow]
  calc
    _ = (((N:ℝ)⁻¹)^(q*n)*(N:ℝ)^(q*n))*
      (((N:ℝ)⁻¹)^q*(N:ℝ)^q)*
      ((q*(n+1):ℝ)^(2*q*(n+1))*2^(q+q)*B^((q+q)*n))*((N:ℝ)⁻¹)^q := by
        ring
    _ = _ := by rw [hc,hc']; ring

end PolynomialWigner
