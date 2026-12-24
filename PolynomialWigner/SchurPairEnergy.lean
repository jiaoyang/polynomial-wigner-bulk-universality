import PolynomialWigner.SchurCentralEnergy

/-! Actual two-resolvent HS control from the four trace coordinates. -/
noncomputable section
namespace PolynomialWigner
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A Schur resolvent with an actual ordinary Hermitian matrix. -/
def schurHermitianResolvent (D : Matrix m m ℂ) (V : Matrix m n ℂ)
    (H : Matrix n n ℂ) (E η : ℝ) : Matrix m m ℂ :=
  D+V*(H-((E : ℂ)+(η : ℂ)*Complex.I) • 1)⁻¹*V.conjTranspose

/-- Changing the spectral sign takes the adjoint of the genuine Schur resolvent. -/
theorem schurHermitianResolvent_adjoint (D : Matrix m m ℂ) (V : Matrix m n ℂ)
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (E η : ℝ) (hD : D.conjTranspose=D) :
    (schurHermitianResolvent D V H E η).conjTranspose = schurHermitianResolvent D V H E (-η) := by
  have hHH : H.conjTranspose=H := hH
  simp only [schurHermitianResolvent,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_nonsing_inv,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_one,hD,hHH,Matrix.mul_assoc]
  congr 5
  simp only [star_add,star_mul,Complex.star_def,map_add,map_mul,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_neg]
  ring

/-- The all-sign central HS estimate is derived from the actual four traces. -/
theorem schur_central_hs_of_four_traces (D B : Matrix m m ℂ) (V : Matrix m n ℂ)
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (E η ηs ηt T : ℝ)
    (hD : D.conjTranspose=D) (hη : 0 < η) (hT : 0 ≤ T)
    (hs : ηs=η ∨ ηs= -η) (ht : ηt=η ∨ ηt= -η)
    (htrace : ∀ s t : Bool, ‖Matrix.trace
      (schurHermitianResolvent D V H E (if s then -η else η)*B*
        schurHermitianResolvent D V H E (if t then -η else η)*B.conjTranspose)‖ ≤ T) :
    rectangularHS ((H-((E : ℂ)+(ηs : ℂ)*Complex.I) • 1)⁻¹*(V.conjTranspose*B*V)*
      (H-((E : ℂ)+(ηt : ℂ)*Complex.I) • 1)⁻¹) ≤ Real.sqrt T/η := by
  have he := hermitian_schur_central_energy H hH E η ηs ηt hη.ne' hs ht D B V hD
  have hp := norm_imaginary_trace_le (schurHermitianResolvent D V H E η)
    (schurHermitianResolvent D V H E (-η)) B B.conjTranspose
    (schurHermitianResolvent_adjoint D V H hH E η hD) T
    (htrace false true) (htrace true false) (htrace false false) (htrace true true)
  have hh : η^2*entryEnergy ((H-((E : ℂ)+(ηs : ℂ)*Complex.I) • 1)⁻¹*(V.conjTranspose*B*V)*
      (H-((E : ℂ)+(ηt : ℂ)*Complex.I) • 1)⁻¹) ≤ T := by
    rw [he]
    exact (Complex.re_le_norm _).trans hp
  unfold rectangularHS
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt hT]
  exact (le_div_iff₀ (sq_pos_of_pos hη)).mpr (by nlinarith [hh])

/-- The exact four-term Schur expansion now yields the actual pair estimate
with only ordinary-resolvent and fixed-lift bounds as additional inputs. -/
theorem schur_pair_hs_of_four_traces (D B : Matrix m m ℂ) (V : Matrix m n ℂ)
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (E η ηs ηt T d b v : ℝ)
    (hD : D.conjTranspose=D) (hη : 0 < η) (hT : 0 ≤ T)
    (hs : ηs=η ∨ ηs= -η) (ht : ηt=η ∨ ηt= -η)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hDb : L2ActionBound D d) (hDstar : L2ActionBound D.conjTranspose d)
    (hB : L2ActionBound B b) (hBstar : L2ActionBound B.conjTranspose b) (hV : L2ActionBound V v)
    (htrace : ∀ s t : Bool, ‖Matrix.trace
      (schurHermitianResolvent D V H E (if s then -η else η)*B*
        schurHermitianResolvent D V H E (if t then -η else η)*B.conjTranspose)‖ ≤ T) :
    rectangularHS (schurHermitianResolvent D V H E ηs*B*schurHermitianResolvent D V H E ηt) ≤
      d*b*rectangularHS D+v^2*b*d*
        (rectangularHS (H-((E : ℂ)+(ηs : ℂ)*Complex.I) • 1)⁻¹+
          rectangularHS (H-((E : ℂ)+(ηt : ℂ)*Complex.I) • 1)⁻¹)+v^2*(Real.sqrt T/η) := by
  apply (schur_two_resolvent_hs_bound D B V _ _ hd hb hv hDb hDstar hB hBstar hV).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (schur_central_hs_of_four_traces D B V H hH E η ηs ηt T hD hη hT hs ht htrace) (sq_nonneg v)) _

end PolynomialWigner
