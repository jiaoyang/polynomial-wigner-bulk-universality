import PolynomialWigner.ActualTraceSizeMoments
import PolynomialWigner.JetMonomials

/-! Exact first derivatives of the actual high-moment test and weighted cuts. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace SmoothTestExpression

theorem eval_differentiate_power (e : SmoothTestExpression) (m : ℕ) (b : Bool) (x y : ℝ) :
    eval x y (differentiate b (power e m)) =
      (m : ℂ)*eval x y e^(m-1)*eval x y (differentiate b e) := by
  induction m with
  | zero => simp [power,differentiate,eval]
  | succ m ih =>
    simp only [power,differentiate,eval,ih,eval_power]
    cases m with
    | zero => simp [power,eval,differentiate]
    | succ m => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring

theorem eval_differentiate_sum (l : List SmoothTestExpression) (b : Bool) (x y : ℝ) :
    eval x y (differentiate b (sum l)) = (l.map (fun e => eval x y (differentiate b e))).sum := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [sum,differentiate,eval,ih,List.map_cons,List.sum_cons]

theorem highMomentTest_first (F : BivariateSmoothJet) (l : List BivariateSmoothJet)
    (m : ℕ) (b : Bool) (x y : ℝ) :
    let q := if b then (0,1) else (1,0)
    let E := (1 + (l.map (fun G => ‖G.value (0,0) x y‖^2)).sum : ℝ)
    (highMomentTest F l m).smoothJet.value q x y =
      star (F.value q x y)*(E : ℂ)^m + star (F.value (0,0) x y)*
        ((m : ℂ)*(E : ℂ)^(m-1)*(l.map (fun G =>
          G.value q x y*star (G.value (0,0) x y)+G.value (0,0) x y*star (G.value q x y))).sum) := by
  have hE : eval x y (.add (.constant 1)
      (sum (l.map (fun G => .mul (.atom G (0,0)) (.conjugate (.atom G (0,0))))))) =
      (1+(l.map (fun G => ‖G.value (0,0) x y‖^2)).sum : ℝ) := by
    simp only [eval,eval_sum,List.map_map,Function.comp_def,Complex.star_def,Complex.mul_conj']
    have he : (l.map (fun G => (‖G.value (0,0) x y‖^2 : ℂ))).sum =
        ((l.map (fun G => ‖G.value (0,0) x y‖^2)).sum : ℝ) := by
      induction l with
      | nil => simp
      | cons G l ih => simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_pow,ih]
    rw [he]
    simp
  change 1+eval x y (sum (l.map (fun G => .mul (.atom G (0,0)) (.conjugate (.atom G (0,0)))))) = _ at hE
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,smoothJet,mixedDerivative,
    Function.iterate_zero,Function.iterate_one,id_eq,highMomentTest,differentiate,eval,
    eval_power,eval_differentiate_power,eval_differentiate_sum,List.map_map,Function.comp_def]
    <;> simp only [Bool.false_eq_true,if_false,if_true,Prod.fst,Prod.snd,zero_add] at *
    <;> change _ = _
    <;> rw [hE]

end SmoothTestExpression

/-- The directional derivative of the high-moment test, expressed using the
undifferentiated traces and one genuine first derivative of each trace. -/
def highMomentFirstValue {ι : Type*} [Fintype ι] (t g : ι → ℂ) (m : ℕ) (i : ι) : ℂ :=
  star (g i)*((regularTraceSize t)^2 : ℝ)^m + star (t i)*
    ((m : ℂ)*((regularTraceSize t)^2 : ℝ)^(m-1)*
      ∑ j, (g j*star (t j)+t j*star (g j)))

/-- The exact positive-power bound retains a separate first derivative of
each trace, so the coordinate sum can use Cauchy--Schwarz afterwards. -/
theorem highMomentFirstValue_norm {ι : Type*} [Fintype ι]
    (t g : ι → ℂ) (m : ℕ) (i : ι) :
    ‖highMomentFirstValue t g m i‖ ≤
      regularTraceSize t^(2*m)*(‖g i‖+2*m*∑ j, ‖g j‖) := by
  let Z := regularTraceSize t
  have hZ : 0 ≤ Z := zero_le_one.trans (one_le_regularTraceSize t)
  have ht (j) : ‖t j‖ ≤ Z := norm_le_regularTraceSize t j
  have hsum : ‖∑ j, (g j*star (t j)+t j*star (g j))‖ ≤
      2*Z*∑ j, ‖g j‖ := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j, 2*Z*‖g j‖ := by
        apply Finset.sum_le_sum
        intro j _
        apply (norm_add_le _ _).trans
        simp only [norm_mul,norm_star]
        have hh := mul_le_mul_of_nonneg_left (ht j) (norm_nonneg (g j))
        nlinarith
      _ = _ := by rw [Finset.mul_sum]
  cases m with
  | zero => simp [highMomentFirstValue]
  | succ m =>
    change ‖star (g i)*(Z^2 : ℝ)^(m+1)+star (t i)*
      (((m+1 : ℕ) : ℂ)*(Z^2 : ℝ)^m*∑ j, (g j*star (t j)+t j*star (g j)))‖ ≤ _
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_star,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hZ,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ‖g i‖*(Z^2)^(m+1)+Z*((m+1)*(Z^2)^m*(2*Z*∑ j, ‖g j‖)) := by
        gcongr
        · exact ht i
        · simpa using norm_add_le (m : ℂ) 1
      _ = Z^(2*(m+1))*(‖g i‖+2*(m+1)*∑ j, ‖g j‖) := by
        simp only [pow_mul,pow_succ,Nat.cast_add,Nat.cast_one]
        ring

/-- The second-cumulant derivative channel uses the initial square-sum
improvement on both factors, without estimating either coordinate sum by
its number of entries. -/
theorem weighted_highMomentFirstValue_sum {ν ι : Type*} [Fintype ν] [Fintype ι]
    (κ Φ : ν → ℂ) (t : ι → ℂ) (g : ν → ι → ℂ) (m : ℕ) (i : ι)
    (K A : ℝ) (B : ι → ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : ∀ j, 0 ≤ B j)
    (hκ : ∀ v, ‖κ v‖ ≤ K) (hΦ : (∑ v, ‖Φ v‖^2) ≤ A^2)
    (hg : ∀ j, (∑ v, ‖g v j‖^2) ≤ (B j)^2) :
    ‖∑ v, κ v*Φ v*highMomentFirstValue t (g v) m i‖ ≤
      K*A*(B i+2*m*∑ j, B j)*regularTraceSize t^(2*m) := by
  let Z := regularTraceSize t
  have hZ : 0 ≤ Z := zero_le_one.trans (one_le_regularTraceSize t)
  have hp (j) := sum_norm_mul_le_of_square_sums Φ (fun v => g v j)
    A (B j) hA (hB j) hΦ (hg j)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v, K*‖Φ v‖*(Z^(2*m)*(‖g v i‖+2*m*∑ j, ‖g v j‖)) := by
      apply Finset.sum_le_sum
      intro v _
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hκ v) (norm_nonneg _))
        (highMomentFirstValue_norm t (g v) m i) (norm_nonneg _) (by positivity)
    _ = K*Z^(2*m)*((∑ v, ‖Φ v‖*‖g v i‖)+2*m*∑ j, ∑ v, ‖Φ v‖*‖g v j‖) := by
      calc
        _ = K*Z^(2*m)*∑ v, (‖Φ v‖*‖g v i‖+2*m*∑ j, ‖Φ v‖*‖g v j‖) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          rw [←Finset.mul_sum]
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm]
    _ ≤ K*Z^(2*m)*(A*B i+2*m*∑ j, A*B j) := by
      gcongr
      · exact hp i
      · exact hp _
    _ = _ := by rw [←Finset.mul_sum]; ring

end PolynomialWigner
