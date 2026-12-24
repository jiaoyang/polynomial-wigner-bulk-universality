import PolynomialWigner.SchurWordScales

/-! Genuine triple resolvent bounds from row Ward and a single operator bound. -/
noncomputable section
namespace PolynomialWigner
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem l2ActionBound_schur_sign (D : Matrix m m ℂ) (V : Matrix m n ℂ)
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (E η ηs d v : ℝ)
    (hη : 0<η) (hηone : η≤1) (hs : ηs=η ∨ ηs= -η) (hd : 0≤d) (hv : 0≤v)
    (hD : L2ActionBound D d) (hV : L2ActionBound V v) (hVs : L2ActionBound V.conjTranspose v) :
    L2ActionBound (schurHermitianResolvent D V H E ηs) (2*(d+v^2)/η) := by
  have ha : |ηs|=η := by rcases hs with rfl | rfl <;> simp [abs_of_pos hη]
  have h := l2ActionBound_schur_resolvent D V H hH E ηs (by rw [ha]; exact hη)
    (by rw [ha]; exact hηone) d v hd hv hD hV hVs
  simpa only [ha] using h

/-- The triple entry bound uses row and column Ward once at each end. -/
theorem hermitian_schur_triple_entry_bound (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs ηt ηu : ℝ) (hη : 0<η) (hηone : η≤1)
    (hs : ηs=η ∨ ηs= -η) (ht : ηt=η ∨ ηt= -η) (hu : ηu=η ∨ ηu= -η)
    (D B C : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (d v M b c : ℝ) (hd : 0≤d) (hv : 0≤v) (hM : 0≤M) (hb : 0≤b) (hc : 0≤c)
    (hDb : L2ActionBound D d) (hDs : L2ActionBound D.conjTranspose d)
    (hV : L2ActionBound V v) (hVs : L2ActionBound V.conjTranspose v)
    (hBs : L2ActionBound B.conjTranspose b) (hCs : L2ActionBound C.conjTranspose c)
    (hdiag : ∀ i,‖schurHermitianResolvent D V H E η i i‖≤M) (i j : m) :
    ‖(schurHermitianResolvent D V H E ηs*B*schurHermitianResolvent D V H E ηt*C*
      schurHermitianResolvent D V H E ηu) i j‖ ≤
      ((2*d^2+2*v^2*M)*b*c*(2*(d+v^2)))/η^2 := by
  let R := Real.sqrt ((2*d^2+2*v^2*M)/η)
  have hR : 0≤R := Real.sqrt_nonneg _
  have hR2 : R^2=(2*d^2+2*v^2*M)/η := Real.sq_sqrt (by positivity)
  have hGt := (l2ActionBound_schur_sign D V H hH E η ηt d v hη hηone ht hd hv hDb hV hVs).conjTranspose (by positivity)
  have hmid : L2ActionBound (B*schurHermitianResolvent D V H E ηt*C).conjTranspose
      (c*(2*(d+v^2)/η)*b) := by
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc,mul_assoc] using (hCs.mul hGt).mul hBs
  have h := norm_sandwich_entry_le
    (schurHermitianResolvent D V H E ηs) (B*schurHermitianResolvent D V H E ηt*C)
    (schurHermitianResolvent D V H E ηu) (c*(2*(d+v^2)/η)*b) R R (by positivity) hR hR hmid
    (fun a=>by rw [hR2]; exact hermitian_schur_row_scale H hH E η ηs hη hηone hs D V hD d v M hDs hV hdiag a)
    (fun a=>by rw [hR2]; exact hermitian_schur_column_scale H hH E η ηu hη hηone hu D V hD d v M hDs hV hdiag a) i j
  simp only [←Matrix.mul_assoc] at h
  apply h.trans_eq
  calc
    R*(c*(2*(d+v^2)/η)*b)*R=R^2*(c*(2*(d+v^2)/η)*b) := by ring
    _ = _ := by rw [hR2]; ring

/-- An HS-controlled regular pair and the final ordinary operator bound give
the triple HS scale, retaining the same square root of Z. -/
theorem hermitian_schur_triple_hs_scale (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs ηt ηu N Z A d v c : ℝ) (hη : 0<η) (hηone : η≤1)
    (hu : ηu=η ∨ ηu= -η) (hd : 0≤d) (hv : 0≤v) (hc : 0≤c)
    (D B C : Matrix m m ℂ) (V : Matrix m n ℂ)
    (hDb : L2ActionBound D d) (hV : L2ActionBound V v) (hVs : L2ActionBound V.conjTranspose v)
    (hCs : L2ActionBound C.conjTranspose c)
    (hpair : rectangularHS (schurHermitianResolvent D V H E ηs*B*
      schurHermitianResolvent D V H E ηt)≤A*Real.sqrt N*Real.sqrt Z/η) :
    rectangularHS (schurHermitianResolvent D V H E ηs*B*schurHermitianResolvent D V H E ηt*C*
      schurHermitianResolvent D V H E ηu) ≤
      (A*c*(2*(d+v^2)))*Real.sqrt N*Real.sqrt Z/η^2 := by
  have hGu := (l2ActionBound_schur_sign D V H hH E η ηu d v hη hηone hu hd hv hDb hV hVs).conjTranspose (by positivity)
  have htail : L2ActionBound (C*schurHermitianResolvent D V H E ηu).conjTranspose
      ((2*(d+v^2)/η)*c) := by simpa only [Matrix.conjTranspose_mul] using hGu.mul hCs
  have hh := rectangularHS_mul_right_le (schurHermitianResolvent D V H E ηs*B*
    schurHermitianResolvent D V H E ηt) (C*schurHermitianResolvent D V H E ηu) (by positivity) htail
  rw [←Matrix.mul_assoc] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hpair (by positivity)).trans_eq (by ring))

end PolynomialWigner
