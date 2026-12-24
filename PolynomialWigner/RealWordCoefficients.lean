import PolynomialWigner.FreePolynomialSeriesProduct

/-! Descent from the real free algebra gives genuinely real word
coefficients, including the canonical reciprocal descriptor series. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- The article's descent-based real-coefficient assumption implies reality
of every literal free-word coefficient. -/
theorem RealCoefficients.coefficient_real {k : ℕ} {p : NCPolynomial k}
    (hp : RealCoefficients p) (w : List (Fin k)) :
    star (freeCoefficients p w)=freeCoefficients p w := by
  obtain ⟨q,rfl⟩ := hp
  suffices h : ∀w,star (freeCoefficients (FreeAlgebra.lift ℝ (fun r=>FreeAlgebra.ι ℂ r) q) w)=
      freeCoefficients (FreeAlgebra.lift ℝ (fun r=>FreeAlgebra.ι ℂ r) q) w from h w
  induction q using FreeAlgebra.induction with
  | grade0 a =>
    intro w
    rw [AlgHom.commutes]
    change star (freeCoefficients (algebraMap ℂ (NCPolynomial k) (a:ℂ)) w)=
      freeCoefficients (algebraMap ℂ (NCPolynomial k) (a:ℂ)) w
    rw [freeCoefficients_algebraMap]
    simp only [Finsupp.single_apply]
    split_ifs <;> simp
  | grade1 r =>
    intro w
    rw [FreeAlgebra.lift_ι_apply]
    have he : freeCoefficients (FreeAlgebra.ι ℂ r)=Finsupp.single [r] 1 := by
      change FreeAlgebra.lift ℂ (fun x=>(MonoidAlgebra.of ℂ (FreeMonoid (Fin k))) (FreeMonoid.of x))
        (FreeAlgebra.ι ℂ r)=_
      rw [FreeAlgebra.lift_ι_apply]
      rfl
    rw [he]
    simp only [Finsupp.single_apply]
    split_ifs <;> simp
  | mul a b ha hb =>
    intro w
    rw [map_mul,freeCoefficients_mul]
    simp only [star_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    split_ifs <;> simp [star_mul,ha,hb,mul_comm]
  | add a b ha hb =>
    intro w
    have hadd (p q : NCPolynomial k) (v : List (Fin k)) :
        freeCoefficients (p+q) v=freeCoefficients p v+freeCoefficients q v := by
      change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p+q)) v=_
      rw [map_add]
      rfl
    simp only [map_add,hadd,star_add,ha,hb]


/-- Ordinary coefficient conjugation preserves word convolution; no reversal
is needed because the coefficient field is commutative. -/
theorem star_wordConvolution {ι : Type*} (f g : List ι → ℂ) (w : List ι) :
    star (wordConvolution f g w)=wordConvolution (fun v=>star (f v)) (fun v=>star (g v)) w := by
  induction w generalizing f with
  | nil => simp [wordConvolution,star_mul,mul_comm]
  | cons r w ih => simp [wordConvolution,star_add,star_mul,mul_comm,ih]

/-- The inverse of a real word series is real whenever its two-sided inverse
identities have been proved. -/
theorem wordSeries_inverse_real {ι : Type*} (f g : List ι → ℂ)
    (hf : ∀w,star (f w)=f w)
    (hfg : wordConvolution f g=wordSeriesUnit)
    (hgf : wordConvolution g f=wordSeriesUnit) :
    ∀w,star (g w)=g w := by
  have hc : wordConvolution f (fun w=>star (g w))=wordSeriesUnit := by
    funext w
    have hs := congrFun hfg w
    have hh := congrArg star hs
    rw [star_wordConvolution] at hh
    simpa only [hf,show star (wordSeriesUnit w)=wordSeriesUnit w by cases w <;> simp [wordSeriesUnit]] using hh
  intro w
  calc
    star (g w)=wordConvolution wordSeriesUnit (fun v=>star (g v)) w := (wordConvolution_unit_left (fun v=>star (g v)) w).symm
    _ = wordConvolution (wordConvolution g f) (fun v=>star (g v)) w := by rw [hgf]
    _ = wordConvolution g (wordConvolution f (fun v=>star (g v))) w := wordConvolution_assoc _ _ _ _
    _ = g w := by rw [hc,wordConvolution_unit_right]

/-- Real coefficients of the polynomial descend to the actual reciprocal
word series on its canonical minimal state space. -/
theorem polynomial_reciprocal_word_real {k : ℕ} (p : NCPolynomial k)
    (hreal : RealCoefficients p) (b₀ : PolynomialMinimalState p)
    (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (hp : SelfAdjointPolynomial p) (w : List (Fin k)) :
    star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀))=
      polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) := by
  let f := polynomialNormalizedCoefficients p
  let g := fun w=>polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)
  have hfg : wordConvolution f g=wordSeriesUnit := polynomial_reciprocal_inverse p b₀ hN hb
  have hfs : wordSeriesAdjoint f=f := by
    dsimp [f]
    rw [polynomialNormalizedCoefficients_eq]
    exact polynomial_normalized_series_symmetric p hp
  have hgs : wordSeriesAdjoint g=g := funext fun w=>(hs w).symm
  have hgf : wordConvolution g f=wordSeriesUnit := by
    have h := congrArg wordSeriesAdjoint hfg
    simpa only [wordSeriesAdjoint_convolution,hfs,hgs,wordSeriesAdjoint_unit] using h
  apply wordSeries_inverse_real f g _ hfg hgf w
  intro v
  dsimp [f,polynomialNormalizedCoefficients]
  split_ifs
  · exact star_one _
  · exact hreal.coefficient_real v

/-- Entrywise real complex matrices are closed under rectangular products. -/
theorem matrix_mul_entrywise_real {m n l : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n l ℂ)
    (hA : ∀i j,star (A i j)=A i j) (hB : ∀i j,star (B i j)=B i j)
    (i : m) (j : l) : star ((A*B) i j)=(A*B) i j := by
  simp only [Matrix.mul_apply,star_sum,star_mul,hA,hB,mul_comm]

/-- A real free polynomial evaluates to a real matrix at every real input
tuple, without requiring that the input matrices commute. -/
theorem RealCoefficients.evalMatrix_real {k N : ℕ} {p : NCPolynomial k}
    (hp : RealCoefficients p) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀r i j,star (X r i j)=X r i j) (i j : Fin N) :
    star (evalMatrix p X i j)=evalMatrix p X i j := by
  have hw (w : List (Fin k)) : ∀i j,star ((w.map X).prod i j)=(w.map X).prod i j := by
    induction w with
    | nil => intro i j; simp [Matrix.one_apply,apply_ite]
    | cons r w ih =>
      simpa only [List.map_cons,List.prod_cons] using matrix_mul_entrywise_real (X r) (w.map X).prod (hX r) ih
  rw [evalMatrix_eq_sum_coefficients]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,star_sum,star_mul,hp.coefficient_real,hw,mul_comm]

end PolynomialWigner
