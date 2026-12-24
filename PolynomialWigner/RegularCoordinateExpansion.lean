import PolynomialWigner.CanonicalRegularFamily
import PolynomialWigner.StochasticArithmetic

/-! Arbitrary regular observables are finite linear combinations of the
canonical coordinate tests used by the proved moment system. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1600000
variable {m : Type*} [Fintype m] [DecidableEq m]

 theorem regularCoordinate_expansion (P B : Matrix m m ℂ) (a₀ : m)
    (hB : Matrix.trace (P*B)=0) :
    (∑a,∑b,B b a • regularCoordinate P a₀ a b)=B := by
  simp only [regularCoordinate,smul_sub,smul_smul,Finset.sum_sub_distrib]
  have hfirst : (∑a,∑b,B b a • Matrix.stdBasisMatrix b a (1:ℂ))=B := by
    ext i j
    simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.stdBasisMatrix,ite_and]
  have hsecond : (∑a,∑b,(B b a*(P a b/P a₀ a₀)) • Matrix.stdBasisMatrix a₀ a₀ (1:ℂ))=0 := by
    simp_rw [←Finset.sum_smul]
    have he : (∑a,∑b,B b a*(P a b/P a₀ a₀))=Matrix.trace (P*B)/P a₀ a₀ := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.sum_div,mul_div_assoc]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring
    rw [he,hB,zero_div,zero_smul]
  rw [hfirst,hsecond,sub_zero]

 theorem regular_bilinear_expansion (P A B : Matrix m m ℂ) (a₀ : m)
    (hA : Matrix.trace (P*A)=0) (hB : Matrix.trace (P*B)=0)
    (F : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ →ₗ[ℂ] ℂ) :
    F A B=∑a,∑b,∑c,∑e,(A b a*B e c)*F (regularCoordinate P a₀ a b) (regularCoordinate P a₀ c e) := by
  conv_lhs => rw [←regularCoordinate_expansion P A a₀ hA,←regularCoordinate_expansion P B a₀ hB]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]
  conv_lhs =>
    arg 2; ext c
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    arg 2; ext c
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro e he
  ring

 theorem regular_bilinear_bound (P A B : Matrix m m ℂ) (a₀ : m)
    (hA : Matrix.trace (P*A)=0) (hB : Matrix.trace (P*B)=0)
    (F : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ →ₗ[ℂ] ℂ) (Z : ℝ)
    (hF : ∀a b c e,‖F (regularCoordinate P a₀ a b) (regularCoordinate P a₀ c e)‖≤Z) :
    ‖F A B‖≤(∑a,∑b,‖A b a‖)*(∑c,∑e,‖B e c‖)*Z := by
  rw [regular_bilinear_expansion P A B a₀ hA hB F]
  calc
    _ ≤ ∑a,∑b,∑c,∑e,(‖A b a‖*‖B e c‖)*Z := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a ha
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b hb
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro c hc
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro e he
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (hF a b c e) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [←Finset.sum_mul,←Finset.mul_sum]

/-- Lifting a fixed internal test is complex linear. -/
def physicalLiftLinearMap (N : ℕ) : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) (Matrix m m ℂ) :=
  (Matrix.diagonalLinearMap (Fin N) ℂ (Matrix m m ℂ)).comp
    (LinearMap.pi fun _=>LinearMap.id)

@[simp] theorem physicalLiftLinearMap_apply (N : ℕ) (A : Matrix m m ℂ) :
    physicalLiftLinearMap N A=physicalLift A := rfl

 def physicalTraceBilinear {N : ℕ}
    (Gs Gt : Matrix (Fin N) (Fin N) (Matrix m m ℂ)) (c : ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ →ₗ[ℂ] ℂ where
  toFun A :=
    { toFun B := Matrix.trace (B*physicalBlockMean c (Gs*physicalLift A*Gt))
      map_add' B C := by simp only [Matrix.add_mul,Matrix.trace_add]
      map_smul' a B := by simp only [Matrix.smul_mul,Matrix.trace_smul,RingHom.id_apply] }
  map_add' A B := by
    ext C
    change Matrix.trace (C*physicalBlockMean c (Gs*physicalLiftLinearMap N (A+B)*Gt))=_
    simp only [map_add,physicalLiftLinearMap_apply,Matrix.mul_add,Matrix.add_mul,
      physicalBlockMean,Matrix.trace_add,smul_add,Matrix.mul_add,Matrix.trace_add]
    rfl
  map_smul' a A := by
    ext C
    change Matrix.trace (C*physicalBlockMean c (Gs*physicalLiftLinearMap N (a • A)*Gt))=_
    simp only [map_smul,physicalLiftLinearMap_apply,Matrix.mul_smul,Matrix.smul_mul,
      physicalBlockMean,Matrix.trace_smul,smul_comm c a,Matrix.mul_smul,Matrix.trace_smul]
    rfl

/-- The canonical trace energy dominates every regular pair, with a fixed
finite coefficient depending only on the two internal observables. -/
theorem canonicalRegularFamily_arbitrary_bound {k d N : ℕ} (P : Pencil k d)
    (b : BoundaryData d) (E η : ℝ) (hη : 0<η)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (A B : InternalMatrix d)
    (hA : Matrix.trace (b.P*A)=0) (hB : Matrix.trace (b.P*B)=0) (s t : Bool) :
    ‖Matrix.trace (B*physicalBlockMean (N:ℂ)⁻¹
      (P.physicalTwoResolvent (schurSignedParameter E η s) (schurSignedParameter E η t) X A))‖≤
      (∑a,∑b,‖A b a‖)*(∑c,∑e,‖B e c‖)*
        regularTraceSize (fun j=>(canonicalRegularFamily b E η hη j).matrixValue P X) := by
  apply regular_bilinear_bound b.P A B 0 hA hB
    (physicalTraceBilinear (P.physicalResolvent (schurSignedParameter E η s) X)
      (P.physicalResolvent (schurSignedParameter E η t) X) (N:ℂ)⁻¹)
  intro a b' c e
  have h := canonicalRegularFamily_coordinate_bound P b E η hη X ((a,b'),false) s t c e
  simpa only [physicalTraceBilinear,LinearMap.coe_mk,AddHom.coe_mk,
    adjointClosedMatrices,ite_false,regularCoordinateFamily] using h

open MeasureTheory Filter in
/-- The finite algebraic extension preserves the proven stochastic law. -/
theorem canonicalRegularFinFamily_arbitrary_stochasticallyDominated
    {k d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Pencil k d) (b : BoundaryData d) (E : ℝ) (η : ℕ → ℝ) (hη : ∀N,0<η N)
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (A B : InternalMatrix d) (hA : Matrix.trace (b.P*A)=0) (hB : Matrix.trace (b.P*B)=0)
    (s t : Bool)
    (hZ : StochasticallyDominated μ
      (fun N ω=>regularTraceSize (fun j=>(canonicalRegularFinFamily b E (η N) (hη N) j).matrixValue P (X N ω)))
      (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>
      ‖Matrix.trace (B*physicalBlockMean (N:ℂ)⁻¹
        (P.physicalTwoResolvent (schurSignedParameter E (η N) s)
          (schurSignedParameter E (η N) t) (X N ω) A))‖) (fun _=>1) := by
  let C : ℝ := (∑a,∑b,‖A b a‖)*(∑c,∑e,‖B e c‖)
  have hC : 0≤C := by dsimp [C]; positivity
  apply (hZ.const_mul C).mono _ (Eventually.of_forall fun _=>le_rfl)
  apply Eventually.of_forall
  intro N ω
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (mul_nonneg hC
    (zero_le_one.trans (one_le_regularTraceSize _)))]
  rw [canonicalRegularFinFamily_energy]
  exact canonicalRegularFamily_arbitrary_bound P b E (η N) (hη N) (X N ω) A B hA hB s t

end PolynomialWigner
