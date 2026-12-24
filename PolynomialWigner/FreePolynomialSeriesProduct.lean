import PolynomialWigner.FreePolynomialFactorization
import PolynomialWigner.ReciprocalSeries
import PolynomialWigner.PositiveWordNilpotency

/-! Literal free-polynomial multiplication agrees with word-series convolution.
Nilpotent FM series are converted to actual free polynomials with proved
coefficients, so cascade factorizations yield polynomial factorizations. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem wordConvolution_zero_right {ι : Type*} (f : List ι → ℂ) (w : List ι) :
    wordConvolution f (fun _ => 0) w = 0 := by
  induction w generalizing f with
  | nil => simp [wordConvolution]
  | cons r w ih => simp [wordConvolution,ih]

theorem wordConvolution_add_right {ι : Type*} (f g h : List ι → ℂ) (w : List ι) :
    wordConvolution f (fun v => g v+h v) w =
      wordConvolution f g w+wordConvolution f h w := by
  induction w generalizing f with
  | nil => simp [wordConvolution,mul_add]
  | cons r w ih => simp only [wordConvolution,ih]; ring

theorem wordConvolution_single_single {ι : Type*} [DecidableEq ι]
    (u v w : List ι) (a b : ℂ) :
    wordConvolution (Finsupp.single u a) (Finsupp.single v b) w =
      Finsupp.single (u++v) (a*b) w := by
  induction u generalizing w with
  | nil =>
    have hz (r : ι) : (fun t => (Finsupp.single ([]:List ι) a) (r::t)) = fun _ => 0 := by
      funext t
      simp
    cases w with
    | nil => by_cases hv : v=[] <;> simp [wordConvolution,hv]
    | cons r w =>
      rw [wordConvolution,hz,wordConvolution_zero_left]
      by_cases hv : v=r::w <;> simp [hv,Finsupp.single_apply]
  | cons r u ih =>
    cases w with
    | nil => simp [wordConvolution]
    | cons s w =>
      by_cases hsr : s=r
      · subst s
        have he : (fun t => (Finsupp.single (r::u) a) (r::t)) = Finsupp.single u a := by
          funext t
          simp [Finsupp.single_apply]
        rw [wordConvolution,he]
        simpa [Finsupp.single_apply] using ih w
      · have he : (fun t => (Finsupp.single (r::u) a) (s::t)) = fun _ => 0 := by
          funext t
          simp [Finsupp.single_apply,Ne.symm hsr]
        simp [wordConvolution,he,wordConvolution_zero_left,Finsupp.single_apply,Ne.symm hsr]

theorem wordConvolution_monoidAlgebra {ι : Type*}
    (f g : MonoidAlgebra ℂ (FreeMonoid ι)) (w : List ι) :
    wordConvolution f g w = (f*g) w := by
  classical
  induction f using Finsupp.induction with
  | zero =>
    change wordConvolution (fun _ => 0) g w = _
    simp [wordConvolution_zero_left]
  | @single_add u a f hu ha ih =>
    let ua : MonoidAlgebra ℂ (FreeMonoid ι) := Finsupp.single u a
    have hg (g : MonoidAlgebra ℂ (FreeMonoid ι)) :
        wordConvolution ua g w = (ua*g) w := by
      induction g using Finsupp.induction with
      | zero =>
        change wordConvolution ua (fun _ => 0) w = _
        simp [wordConvolution_zero_right]
      | @single_add v b g hv hb ihg =>
        change wordConvolution ua (fun t => Finsupp.single v b t+g t) w = _
        rw [wordConvolution_add_right,mul_add,Finsupp.add_apply,ihg]
        congr 1
        change wordConvolution (Finsupp.single u a)
          (Finsupp.single v b) w = _
        calc
          _ = Finsupp.single (List.append u v) (a*b) w := by
            convert wordConvolution_single_single (ι := ι) u v w a b using 1
          _ = _ := by
            change _ = ((MonoidAlgebra.single u a : MonoidAlgebra ℂ (FreeMonoid ι))*
              (MonoidAlgebra.single v b : MonoidAlgebra ℂ (FreeMonoid ι))) w
            rw [MonoidAlgebra.single_mul_single]
            rfl
    change wordConvolution (fun t => ua t+f t) g w = _
    rw [wordConvolution_add_left,add_mul,Finsupp.add_apply,hg,ih]

theorem freeCoefficients_mul_wordConvolution {k : ℕ} (p q : NCPolynomial k)
    (w : List (Fin k)) :
    freeCoefficients (p*q) w = wordConvolution (freeCoefficients p) (freeCoefficients q) w := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p*q)) w = _
  rw [map_mul]
  exact (wordConvolution_monoidAlgebra
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid p)
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid q) w).symm

def polynomialOfFiniteSeries {k : ℕ} (f : List (Fin k) → ℂ)
    (hf : (Function.support f).Finite) : NCPolynomial k :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Fin k)).symm
    (Finsupp.ofSupportFinite f hf)

@[simp] theorem freeCoefficients_polynomialOfFiniteSeries {k : ℕ}
    (f : List (Fin k) → ℂ) (hf : (Function.support f).Finite) (w : List (Fin k)) :
    freeCoefficients (polynomialOfFiniteSeries f hf) w = f w := by
  simp [freeCoefficients,polynomialOfFiniteSeries,Finsupp.ofSupportFinite]

theorem finite_support_of_word_length_bound {k : ℕ} (f : List (Fin k) → ℂ)
    (n : ℕ) (hf : ∀ w, n < w.length → f w=0) : (Function.support f).Finite := by
  have hr : Set.Finite (Set.range (fun w : TruncatedWord k n => w.val)) := Set.finite_range _
  apply hr.subset
  intro w hw
  refine ⟨⟨w,?_⟩,rfl⟩
  exact le_of_not_gt (fun h => hw (hf w h))

variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem fmWordSeries_eq_zero_of_nilpotent (N : Fin k → Module.End ℂ V)
    (b : Fin k → V) (c : V →ₗ[ℂ] ℂ) (n : ℕ) (hn : JointlyNilpotentAt N n)
    (w : List (Fin k)) (hw : n < w.length) : fmWordSeries N b c w=0 := by
  cases w using List.reverseRecOn with
  | nil => simp [fmWordSeries,fmWordState]
  | append_singleton w r ih =>
    rw [fmWordSeries_append_singleton, wordProduct_eq_zero_of_length_ge N n hn w (by simp only [List.length_append, List.length_singleton] at hw; omega)]
    simp

theorem nilpotentFMSeries_finite_support (N : Fin k → Module.End ℂ V)
    (b : Fin k → V) (c : V →ₗ[ℂ] ℂ) (n : ℕ) (hn : JointlyNilpotentAt N n) :
    (Function.support (fun w => wordSeriesUnit w+fmWordSeries N b c w)).Finite := by
  apply finite_support_of_word_length_bound _ n
  intro w hw
  rw [fmWordSeries_eq_zero_of_nilpotent N b c n hn w hw,add_zero]
  cases w with
  | nil => simp at hw
  | cons r w => rfl

def nilpotentFMPolynomial (N : Fin k → Module.End ℂ V)
    (b : Fin k → V) (c : V →ₗ[ℂ] ℂ) (n : ℕ) (hn : JointlyNilpotentAt N n) : NCPolynomial k :=
  polynomialOfFiniteSeries (fun w => wordSeriesUnit w+fmWordSeries N b c w)
    (nilpotentFMSeries_finite_support N b c n hn)

@[simp] theorem freeCoefficients_nilpotentFMPolynomial (N : Fin k → Module.End ℂ V)
    (b : Fin k → V) (c : V →ₗ[ℂ] ℂ) (n : ℕ) (hn : JointlyNilpotentAt N n)
    (w : List (Fin k)) :
    freeCoefficients (nilpotentFMPolynomial N b c n hn) w = wordSeriesUnit w+fmWordSeries N b c w :=
  freeCoefficients_polynomialOfFiniteSeries _ _ _

/-- A nonzero reachable/observable nilpotent state space cannot represent a
constant transfer polynomial. This proves nontriviality of cascade factors. -/
theorem nilpotentFMPolynomial_nonconstant [Nontrivial V]
    (N : Fin k → Module.End ℂ V) (b : Fin k → V) (c : V →ₗ[ℂ] ℂ)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c) :
    Nonconstant (nilpotentFMPolynomial N b c n hn) := by
  intro a heq
  have hz (w : List (Fin k)) (r : Fin k) : c (wordProduct N w (b r)) = 0 := by
    have hh := congrArg (fun p : NCPolynomial k => freeCoefficients p (w++[r])) heq
    dsimp only at hh
    rw [freeCoefficients_nilpotentFMPolynomial,freeCoefficients_algebraMap,
      fmWordSeries_append_singleton] at hh
    have hu : wordSeriesUnit (w++[r]) = 0 := by cases w <;> rfl
    simpa [hu] using hh
  have hzero := jointlyNilpotentAt_of_eventually_zero_coefficients N b c hr ho 0
    (fun w _ r => hz w r) [] rfl
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  have hv0 := congrArg (fun T : Module.End ℂ V => T v) hzero
  exact hv (by simpa [wordProduct] using hv0)

end PolynomialWigner
