import PolynomialWigner.SchurRowWard

/-! Deterministic descent of actual Schur resolvent entries to microscopic
heights. This proves the estimate used in Lemma 4.3 directly from the spectral
representation, without a differential inequality assumption. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem scalar_shift_ne_zero (x E η : ℝ) (hη : η ≠ 0) :
    (x:ℂ)-((E:ℂ)+(η:ℂ)*Complex.I) ≠ 0 := by
  intro h
  apply hη
  have hh := congrArg Complex.im h
  simpa using hh

theorem reciprocal_height_comparison (x E : ℝ) {η t : ℝ} (hη : 0<η) (hηt : η≤t) :
    ‖((x:ℂ)-((E:ℂ)+(η:ℂ)*Complex.I))⁻¹‖ ≤
      (t/η)*‖((x:ℂ)-((E:ℂ)+(t:ℂ)*Complex.I))⁻¹‖ := by
  have ht : 0<t := hη.trans_le hηt
  have hdη : 0<(x-E)^2+η^2 := by positivity
  have hdt : 0<(x-E)^2+t^2 := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg ht.le hη.le) (norm_nonneg _))).mp
  rw [mul_pow,div_pow,reciprocal_shift_norm_sq,reciprocal_shift_norm_sq]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  rw [inv_mul_eq_div,←div_eq_mul_inv]
  apply (div_le_div_iff₀ hdη hdt).mpr
  have hst : η^2≤t^2 := pow_le_pow_left₀ hη.le hηt 2
  nlinarith [mul_nonneg (sq_nonneg (x-E)) (sub_nonneg.mpr hst)]

theorem reciprocal_height_difference_bound (x E : ℝ) {η t : ℝ}
    (hη : 0<η) (hηt : η≤t) :
    ‖((x:ℂ)-((E:ℂ)+(η:ℂ)*Complex.I))⁻¹-
      ((x:ℂ)-((E:ℂ)+(t:ℂ)*Complex.I))⁻¹‖ ≤
      ((t-η)*t/η)*‖((x:ℂ)-((E:ℂ)+(t:ℂ)*Complex.I))⁻¹‖^2 := by
  have ht : 0<t := hη.trans_le hηt
  let a : ℂ := (x:ℂ)-((E:ℂ)+(η:ℂ)*Complex.I)
  let b : ℂ := (x:ℂ)-((E:ℂ)+(t:ℂ)*Complex.I)
  have ha : a≠0 := scalar_shift_ne_zero x E η hη.ne'
  have hb : b≠0 := scalar_shift_ne_zero x E t ht.ne'
  have he : a⁻¹-b⁻¹ = -((t-η:ℝ):ℂ)*Complex.I*a⁻¹*b⁻¹ := by
    have hab : b-a = -((t-η:ℝ):ℂ)*Complex.I := by
      dsimp [a,b]
      push_cast
      ring
    calc
      a⁻¹-b⁻¹ = (b-a)*a⁻¹*b⁻¹ := by field_simp
      _ = _ := by rw [hab]
  change ‖a⁻¹-b⁻¹‖≤((t-η)*t/η)*‖b⁻¹‖^2
  rw [he,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hηt),Complex.norm_I,mul_one]
  calc
    _ ≤ (t-η)*((t/η)*‖b⁻¹‖)*‖b⁻¹‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (reciprocal_height_comparison x E hη hηt)
          (sub_nonneg.mpr hηt)) (norm_nonneg _)
    _ = _ := by ring

section Spectral
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A uniform diagonal bound at height t controls the change of every Schur
entry down to any positive smaller height. -/
theorem spectral_schur_height_difference_bound
    (x : n → ℝ) (E : ℝ) {η t C : ℝ} (hη : 0<η) (hηt : η≤t)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (hdiag : ∀ i, (hermitianImag (D+V*scalarSpectralResolvent x E t*V.conjTranspose) i i).re≤C)
    (i j : m) :
    ‖(D+V*scalarSpectralResolvent x E η*V.conjTranspose) i j-
      (D+V*scalarSpectralResolvent x E t*V.conjTranspose) i j‖≤((t-η)/η)*C := by
  have ht : 0<t := hη.trans_le hηt
  let r := fun a => ((x a:ℂ)-((E:ℂ)+(t:ℂ)*Complex.I))⁻¹
  let K := (t-η)*t/η
  have hK : 0≤K := div_nonneg (mul_nonneg (sub_nonneg.mpr hηt) ht.le) hη.le
  have hrow (i : m) : rowEnergy (V*scalarSpectralResolvent x E t) i≤C/t := by
    apply (le_div_iff₀ ht).mpr
    have hw := spectral_schur_row_ward x E t t (Or.inl rfl) D V hD i
    simpa only [mul_comm] using hw.le.trans (hdiag i)
  have hpoint (a : n) :
      ‖V i a * (((x a:ℂ)-((E:ℂ)+(η:ℂ)*Complex.I))⁻¹-r a) * star (V j a)‖≤
        K/2*(‖V i a*r a‖^2+‖V j a*r a‖^2) := by
    rw [norm_mul,norm_mul,norm_star]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (reciprocal_height_difference_bound (x a) E hη hηt)
        (norm_nonneg _)) (norm_nonneg _)).trans
    dsimp [K,r]
    rw [norm_mul,norm_mul,mul_pow,mul_pow]
    have hh := mul_nonneg hK (sq_nonneg (‖V i a‖-‖V j a‖))
    have hh' := mul_nonneg hh (sq_nonneg ‖((x a:ℂ)-((E:ℂ)+(t:ℂ)*Complex.I))⁻¹‖)
    dsimp [K] at hh'
    nlinarith only [hh']
  have he : (D+V*scalarSpectralResolvent x E η*V.conjTranspose) i j-
      (D+V*scalarSpectralResolvent x E t*V.conjTranspose) i j =
        ∑ a, V i a*(((x a:ℂ)-((E:ℂ)+(η:ℂ)*Complex.I))⁻¹-r a)*star (V j a) := by
    simp only [Matrix.add_apply,add_sub_add_left_eq_sub,scalarSpectralResolvent]
    simp only [Matrix.mul_apply,Matrix.mul_diagonal,Matrix.conjTranspose_apply,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Matrix.diagonal_apply]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    dsimp [r]
    ring
  rw [he]
  calc
    _ ≤ ∑ a, K/2*(‖V i a*r a‖^2+‖V j a*r a‖^2) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hpoint a)
    _ = K/2*(rowEnergy (V*scalarSpectralResolvent x E t) i+
        rowEnergy (V*scalarSpectralResolvent x E t) j) := by
      simp only [rowEnergy,scalarSpectralResolvent,Matrix.mul_diagonal,r,
        ←Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ K/2*(C/t+C/t) := mul_le_mul_of_nonneg_left (add_le_add (hrow i) (hrow j)) (by positivity)
    _ = ((t-η)/η)*C := by dsimp [K]; field_simp; ring

/-- A bounded comparison-height resolvent gives bounded microscopic entries
with only the ratio of the two heights as a loss. -/
theorem spectral_schur_height_entry_bound
    (x : n → ℝ) (E : ℝ) {η t C : ℝ} (hη : 0<η) (hηt : η≤t)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (hentry : ∀ i j, ‖(D+V*scalarSpectralResolvent x E t*V.conjTranspose) i j‖≤C)
    (i j : m) :
    ‖(D+V*scalarSpectralResolvent x E η*V.conjTranspose) i j‖≤(t/η)*C := by
  have hdiag (i : m) :
      (hermitianImag (D+V*scalarSpectralResolvent x E t*V.conjTranspose) i i).re≤C := by
    have he (A : Matrix m m ℂ) : (hermitianImag A i i).re=(A i i).im := by
      simp [hermitianImag,Matrix.smul_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,
        Complex.mul_re,Complex.star_def,Complex.I_mul]
      ring
    rw [he]
    exact (Complex.im_le_norm _).trans (hentry i i)
  have hd := spectral_schur_height_difference_bound x E hη hηt D V hD hdiag i j
  have htriangle := norm_add_le
    ((D+V*scalarSpectralResolvent x E η*V.conjTranspose) i j-
      (D+V*scalarSpectralResolvent x E t*V.conjTranspose) i j)
    ((D+V*scalarSpectralResolvent x E t*V.conjTranspose) i j)
  rw [sub_add_cancel] at htriangle
  apply htriangle.trans ((add_le_add hd (hentry i j)).trans_eq ?_)
  field_simp
  ring

/-- Height descent for an actual Hermitian matrix resolvent and a genuine
rectangular lift. All spectral data are constructed by the spectral theorem. -/
theorem hermitian_schur_height_entry_bound
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (E : ℝ)
    {η t C : ℝ} (hη : 0<η) (hηt : η≤t)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (hentry : ∀ i j,
      ‖(D+V*(H-((E:ℂ)+(t:ℂ)*Complex.I) • 1)⁻¹*V.conjTranspose) i j‖≤C)
    (i j : m) :
    ‖(D+V*(H-((E:ℂ)+(η:ℂ)*Complex.I) • 1)⁻¹*V.conjTranspose) i j‖≤(t/η)*C := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have he (a : ℝ) (ha : 0<a) :
      D+V*(H-((E:ℂ)+(a:ℂ)*Complex.I) • 1)⁻¹*V.conjTranspose =
        D+(V*U)*scalarSpectralResolvent hH.eigenvalues E a*(V*U).conjTranspose := by
    rw [hermitian_resolvent_spectral H hH _ (by simpa using ha.ne')]
    simp only [U,scalarSpectralResolvent,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rfl
  rw [he η hη]
  have ht : 0<t := hη.trans_le hηt
  exact spectral_schur_height_entry_bound hH.eigenvalues E hη hηt D (V*U) hD
    (fun i j => by rw [←he t ht]; exact hentry i j) i j

end Spectral

end PolynomialWigner
