import PolynomialWigner.SchurL2Bounds
import PolynomialWigner.SchurRowWard

/-! Actual Hermitian Schur row/column bounds and pair/triple entry bounds. -/
noncomputable section
namespace PolynomialWigner
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The spectral row Ward bound applies to the actual ordinary resolvent. -/
theorem hermitian_schur_row_bound (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs : ℝ) (hη : 0 < η) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (d v : ℝ) (hDb : L2ActionBound D.conjTranspose d) (hV : L2ActionBound V v) (i : m) :
    rowEnergy (schurHermitianResolvent D V H E ηs) i ≤
      2*d^2+2*v^2/η*(hermitianImag (schurHermitianResolvent D V H E η) i i).re := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU : U.conjTranspose*U=1 := unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hVU : L2ActionBound (V*U) v := by simpa only [mul_one] using hV.mul (l2ActionBound_unitary U hU)
  have hz (a : ℝ) (ha : a=η ∨ a= -η) : ((E : ℂ)+(a : ℂ)*Complex.I).im ≠ 0 := by
    rcases ha with rfl | rfl <;> simpa using hη.ne'
  have hspectral (a : ℝ) (ha : a=η ∨ a= -η) :
      schurHermitianResolvent D V H E a =
        D+(V*U)*scalarSpectralResolvent hH.eigenvalues E a*(V*U).conjTranspose := by
    unfold schurHermitianResolvent
    rw [hermitian_resolvent_spectral H hH _ (hz a ha)]
    simp only [Matrix.conjTranspose_mul,Matrix.star_eq_conjTranspose,Matrix.mul_assoc]
    rfl
  rw [hspectral ηs hs,hspectral η (Or.inl rfl)]
  exact spectral_schur_row_bound hH.eigenvalues E η ηs hη hs D (V*U) hD d v hDb hVU i

/-- The diagonal imaginary-part identity has no off-diagonal contribution. -/
theorem schur_hermitianImag_diagonal_re (A : Matrix m m ℂ) (i : m) :
    (hermitianImag A i i).re = (A i i).im := by
  change (((2*Complex.I)⁻¹)*(A i i-star (A i i))).re = _
  rw [Complex.star_def,Complex.sub_conj]
  have he : ((2*Complex.I)⁻¹)*(2*(A i i).im*Complex.I) = ((A i i).im : ℂ) := by
    field_simp
    ring
  push_cast
  rw [he,Complex.ofReal_re]

/-- The original one-resolvent diagonal bound yields (3.19), uniformly in
both signs and without using the operator norm twice. -/
theorem hermitian_schur_row_scale (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs : ℝ) (hη : 0 < η) (hηone : η ≤ 1) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (d v M : ℝ) (hDb : L2ActionBound D.conjTranspose d) (hV : L2ActionBound V v)
    (hdiag : ∀ i, ‖schurHermitianResolvent D V H E η i i‖ ≤ M) (i : m) :
    rowEnergy (schurHermitianResolvent D V H E ηs) i ≤ (2*d^2+2*v^2*M)/η := by
  have hh := hermitian_schur_row_bound H hH E η ηs hη hs D V hD d v hDb hV i
  rw [schur_hermitianImag_diagonal_re] at hh
  apply hh.trans
  have him : (schurHermitianResolvent D V H E η i i).im ≤ M := (Complex.im_le_norm _).trans (hdiag i)
  apply (add_le_add_left (mul_le_mul_of_nonneg_left him (by positivity)) _).trans
  apply (le_div_iff₀ hη).mpr
  have he : (2*d^2+2*v^2/η*M)*η = 2*d^2*η+2*v^2*M := by field_simp <;> ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hηone (sq_nonneg d)]

/-- Column bounds follow from the actual adjoint identity and the opposite sign. -/
theorem hermitian_schur_column_scale (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs : ℝ) (hη : 0 < η) (hηone : η ≤ 1) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (d v M : ℝ) (hDb : L2ActionBound D.conjTranspose d) (hV : L2ActionBound V v)
    (hdiag : ∀ i, ‖schurHermitianResolvent D V H E η i i‖ ≤ M) (i : m) :
    rowEnergy (schurHermitianResolvent D V H E ηs).conjTranspose i ≤ (2*d^2+2*v^2*M)/η := by
  rw [schurHermitianResolvent_adjoint D V H hH E ηs hD]
  apply hermitian_schur_row_scale H hH E η (-ηs) hη hηone _ D V hD d v M hDb hV hdiag i
  rcases hs with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg η)

/-- The actual pair entry bound in (3.15) is a row-column estimate. -/
theorem hermitian_schur_pair_entry_bound (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs ηt : ℝ) (hη : 0 < η) (hηone : η ≤ 1)
    (hs : ηs=η ∨ ηs= -η) (ht : ηt=η ∨ ηt= -η)
    (D B : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (d v M b : ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hDb : L2ActionBound D.conjTranspose d) (hV : L2ActionBound V v)
    (hB : L2ActionBound B.conjTranspose b)
    (hdiag : ∀ i, ‖schurHermitianResolvent D V H E η i i‖ ≤ M) (i j : m) :
    ‖(schurHermitianResolvent D V H E ηs*B*schurHermitianResolvent D V H E ηt) i j‖ ≤
      ((2*d^2+2*v^2*M)*b)/η := by
  let R := Real.sqrt ((2*d^2+2*v^2*M)/η)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2=(2*d^2+2*v^2*M)/η := Real.sq_sqrt (by positivity)
  apply (norm_sandwich_entry_le _ B _ b R R hb hR hR hB
    (fun a => by rw [hR2]; exact hermitian_schur_row_scale H hH E η ηs hη hηone hs D V hD d v M hDb hV hdiag a)
    (fun a => by rw [hR2]; exact hermitian_schur_column_scale H hH E η ηt hη hηone ht D V hD d v M hDb hV hdiag a) i j).trans_eq
  calc
    R*b*R = R^2*b := by ring
    _ = _ := by rw [hR2]; ring

end PolynomialWigner
