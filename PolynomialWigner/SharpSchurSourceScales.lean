import PolynomialWigner.OrdinaryBootstrapScales
import PolynomialWigner.SchurSourceScalarAlgebra

/-! One final use of the genuine source bounds on the proved weak branch
recovers the optimal entrywise square-root scale, up to stochastic losses. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

 def Pencil.sharpQuadraticConstant (P : Pencil k d) (m : ℝ) : ℝ :=
  Real.sqrt (2*P.schurCoefficientEnergyConstant*(d+1:ℝ)*(m+3))
 def Pencil.sharpLinearConstant (P : Pencil k d) (m : ℝ) : ℝ :=
  Real.sqrt (2*(∑r,entryEnergy (P.K r))*(d+1:ℝ)*(m+3))
 def Pencil.sharpDysonConstant (P : Pencil k d) (m Q : ℝ) : ℝ :=
  1+P.sharpQuadraticConstant m+‖P.varianceCLM‖*(m+1+4*(d+1:ℝ)^3*Q*(m+2))

 theorem sqrt_product_le_product {n t : ℝ} (hn : 0<n) (ht : 0<t) (hnt : 1≤n*t) :
    Real.sqrt n*Real.sqrt t≤n*t := by
  rw [←Real.sqrt_mul hn.le]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

 theorem Pencil.branchDysonScale_le_squareRoot (P : Pencil k d) {n t m Q A : ℝ}
    (hn : 0<n) (ht : 0<t) (ht1 : t≤1) (hnt : 1≤n*t)
    (hm : 0≤m) (hQ : 0≤Q) (hA : 1≤A) :
    P.branchDysonScale n t m Q A≤P.sharpDysonConstant m Q*A^2/(Real.sqrt n*Real.sqrt t) := by
  have hA0 : 0≤A := zero_le_one.trans hA
  have hA2 : 1≤A^2 := by nlinarith
  have hnroot : 0<Real.sqrt n := Real.sqrt_pos.mpr hn
  have htroot : 0<Real.sqrt t := Real.sqrt_pos.mpr ht
  have hden : 0<Real.sqrt n*Real.sqrt t := mul_pos hnroot htroot
  have hroot1 : Real.sqrt t≤1 := by simpa using Real.sqrt_le_sqrt ht1
  have hrootn : Real.sqrt n*Real.sqrt t≤Real.sqrt n := by nlinarith
  have hdi : A/Real.sqrt n≤A^2/(Real.sqrt n*Real.sqrt t) := by
    apply (div_le_div_of_nonneg_right (show A≤A^2 by nlinarith) hnroot.le).trans
    exact div_le_div_of_nonneg_left (sq_nonneg A) hden hrootn
  have hqu : P.branchQuadraticScale n t m A≤P.sharpQuadraticConstant m*A^2/(Real.sqrt n*Real.sqrt t) := by
    have hh := quadratic_sqrt_scale_le P.schurCoefficientEnergyConstant_nonneg
      (by positivity : (0:ℝ)≤d+1) hn ht ht1 hA0 (show 0≤m+2 by linarith)
    simpa only [Pencil.branchQuadraticScale,Pencil.sharpQuadraticConstant,show m+2+1=m+3 by ring] using hh
  have hrow : 2*A^2+2*A^2*(m+1)/t≤2*(m+2)*A^2/t := by
    simpa only [show m+1+1=m+2 by ring] using schur_row_scale_le (A:=A) ht ht1 (show 0≤m+1 by linarith)
  have hbase : m+1≤(m+1)*A^2/t := by
    apply (le_div_iff₀ ht).mpr
    exact mul_le_mul_of_nonneg_left (ht1.trans hA2) (by positivity)
  have hrem : ‖P.varianceCLM‖*n⁻¹*(m+1+(d+1:ℝ)^3*(2*Q)*(2*A^2+2*A^2*(m+1)/t))≤
      (‖P.varianceCLM‖*(m+1+4*(d+1:ℝ)^3*Q*(m+2)))*A^2/(Real.sqrt n*Real.sqrt t) := by
    calc
      _≤‖P.varianceCLM‖*n⁻¹*((m+1)*A^2/t+(d+1:ℝ)^3*(2*Q)*(2*(m+2)*A^2/t)) := by
        gcongr
      _=(‖P.varianceCLM‖*(m+1+4*(d+1:ℝ)^3*Q*(m+2)))*A^2/(n*t) := by ring
      _≤_ := div_le_div_of_nonneg_left (by positivity) hden (sqrt_product_le_product hn ht hnt)
  unfold Pencil.branchDysonScale
  exact (add_le_add (add_le_add hdi hqu) hrem).trans_eq (by unfold Pencil.sharpDysonConstant; ring)

 theorem Pencil.branchLinearScale_le_squareRoot (P : Pencil k d) {n t m A : ℝ}
    (hn : 0<n) (ht : 0<t) (ht1 : t≤1) (hm : 0≤m) (hA : 0≤A) :
    P.branchLinearScale n t m A≤P.sharpLinearConstant m*A^2/(Real.sqrt n*Real.sqrt t) := by
  have hh := linear_sqrt_scale_le (K:=∑r : Fin k,entryEnergy (P.K r))
    (Finset.sum_nonneg (fun r _=>entryEnergy_nonneg (P.K r)))
    (by positivity : (0:ℝ)≤d+1) hn ht ht1 hA (show 0≤m+2 by linarith)
  simpa only [Pencil.branchLinearScale,Pencil.sharpLinearConstant,show m+2+1=m+3 by ring] using hh

 def Pencil.sharpEntrywiseConstant (P : Pencil k d) (C m Q : ℝ) : ℝ :=
  1+(d+1:ℝ)^2*m*(m+1)*(‖P.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*(m+1))+1)*P.sharpDysonConstant m Q+
    (d+1:ℝ)*(m+1)*P.sharpLinearConstant m

 theorem Pencil.sharpEntrywiseConstant_pos (P : Pencil k d) {C m Q : ℝ}
    (hC : 0≤C) (hm : 0≤m) (hQ : 0≤Q) : 0<P.sharpEntrywiseConstant C m Q := by
  unfold Pencil.sharpEntrywiseConstant Pencil.sharpDysonConstant Pencil.sharpLinearConstant Pencil.sharpQuadraticConstant
  positivity

 theorem Pencil.branchErrorScale_le_squareRoot (P : Pencil k d) {n t C m r Q A : ℝ}
    (hn : 0<n) (ht : 0<t) (ht1 : t≤1) (hnt : 1≤n*t)
    (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (hr1 : r≤1) (hQ : 0≤Q) (hA : 1≤A) :
    P.branchErrorScale n t C m r Q A≤P.sharpEntrywiseConstant C m Q*A^2/(Real.sqrt n*Real.sqrt t) := by
  have hA0 := zero_le_one.trans hA
  have he := P.branchDysonScale_le_squareRoot hn ht ht1 hnt hm hQ hA
  have hl := P.branchLinearScale_le_squareRoot hn ht ht1 hm hA0
  have hKe : 0≤P.sharpDysonConstant m Q := by
    unfold Pencil.sharpDysonConstant Pencil.sharpQuadraticConstant
    positivity
  have hKl : 0≤P.sharpLinearConstant m := Real.sqrt_nonneg _
  have hden : 0<Real.sqrt n*Real.sqrt t := mul_pos (Real.sqrt_pos.mpr hn) (Real.sqrt_pos.mpr ht)
  have he0 := P.branchDysonScale_nonneg hn.le ht.le hm hQ hA0
  have hl0 := P.branchLinearScale_nonneg (n:=n) (t:=t) (m:=m) hA0
  have hmain0 : 0≤(d+1:ℝ)^2*m*(m+1)*(‖P.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*(m+1))+1)*P.sharpDysonConstant m Q := by positivity
  have hextra0 : 0≤(d+1:ℝ)*(m+1)*P.sharpLinearConstant m := by positivity
  unfold Pencil.branchErrorScale Pencil.entrywiseImprovementScale
  apply max_le
  · calc
      _≤(d+1:ℝ)^2*m*(m+1)*(‖P.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*
          (P.sharpDysonConstant m Q*A^2/(Real.sqrt n*Real.sqrt t))*(m+1))+
          P.sharpDysonConstant m Q*A^2/(Real.sqrt n*Real.sqrt t)) := by
        gcongr
      _=((d+1:ℝ)^2*m*(m+1)*(‖P.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*(m+1))+1)*P.sharpDysonConstant m Q)*
          A^2/(Real.sqrt n*Real.sqrt t) := by ring
      _≤_ := by
        apply div_le_div_of_nonneg_right _ hden.le
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg A)
        unfold Pencil.sharpEntrywiseConstant
        linarith
  · calc
      _≤(d+1:ℝ)*(m+1)*(P.sharpLinearConstant m*A^2/(Real.sqrt n*Real.sqrt t)) := by gcongr
      _=((d+1:ℝ)*(m+1)*P.sharpLinearConstant m)*A^2/(Real.sqrt n*Real.sqrt t) := by ring
      _≤_ := by
        apply div_le_div_of_nonneg_right _ hden.le
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg A)
        unfold Pencil.sharpEntrywiseConstant
        linarith

end PolynomialWigner
