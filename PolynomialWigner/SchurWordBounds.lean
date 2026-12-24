import PolynomialWigner.ActualSchurRows
import PolynomialWigner.CoefficientCutScales

/-! Ordinary Schur word bounds directly from one-resolvent diagonal control
and actual four-sign traces. No differentiated-word hypothesis is used. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Summing the row Ward estimate gives the one-resolvent HS bound. -/
theorem hermitian_schur_energy_scale (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs : ℝ) (hη : 0<η) (hηone : η≤1) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (d v M : ℝ) (hDb : L2ActionBound D.conjTranspose d) (hV : L2ActionBound V v)
    (hdiag : ∀ i,‖schurHermitianResolvent D V H E η i i‖≤M) :
    entryEnergy (schurHermitianResolvent D V H E ηs) ≤
      (Fintype.card m : ℝ)*(2*d^2+2*v^2*M)/η := by
  have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    hermitian_schur_row_scale H hH E η ηs hη hηone hs D V hD d v M hDb hV hdiag i)
  simpa only [entryEnergy,rowEnergy,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_assoc] using h

theorem entryEnergy_le_card_action (D : Matrix m m ℂ) (d : ℝ)
    (hD : L2ActionBound D.conjTranspose d) : entryEnergy D≤(Fintype.card m : ℝ)*d^2 := by
  have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>rowEnergy_le_action D d hD i)
  simpa only [entryEnergy,rowEnergy,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

theorem rectangularHS_neg (A : Matrix m n ℂ) : rectangularHS (-A)=rectangularHS A := by
  simp [rectangularHS,entryEnergy]

/-- A Schur expansion using the full one-resolvent HS norms. This avoids
requiring a separate estimate for the compressed ordinary resolvent. -/
theorem schur_pair_hs_from_full_single (D B : Matrix m m ℂ) (V : Matrix m n ℂ)
    (gs gt : Matrix n n ℂ) (d b v : ℝ) (hd : 0≤d) (hb : 0≤b) (hv : 0≤v)
    (hD : L2ActionBound D d) (hDs : L2ActionBound D.conjTranspose d)
    (hB : L2ActionBound B b) (hBs : L2ActionBound B.conjTranspose b)
    (hV : L2ActionBound V v) :
    rectangularHS ((D+V*gs*V.conjTranspose)*B*(D+V*gt*V.conjTranspose)) ≤
      d*b*(rectangularHS (D+V*gs*V.conjTranspose)+rectangularHS (D+V*gt*V.conjTranspose)+rectangularHS D)+
        v^2*rectangularHS (gs*(V.conjTranspose*B*V)*gt) := by
  have he : (D+V*gs*V.conjTranspose)*B*(D+V*gt*V.conjTranspose) =
      D*B*(D+V*gt*V.conjTranspose)+(D+V*gs*V.conjTranspose)*B*D+(-(D*B*D))+
        V*(gs*(V.conjTranspose*B*V)*gt)*V.conjTranspose := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    abel
  rw [he]
  apply (rectangularHS_add_le _ _).trans
  apply add_le_add ((rectangularHS_add_le _ _).trans (add_le_add (rectangularHS_add_le _ _) le_rfl))
    (rectangularHS_sandwich_le V _ hv hV) |>.trans
  rw [rectangularHS_neg]
  have ht := rectangularHS_mul_le (D*B) (D+V*gt*V.conjTranspose) (mul_nonneg hd hb) (hD.mul hB)
  have hs := rectangularHS_mul_right_le (D+V*gs*V.conjTranspose) (B*D) (mul_nonneg hd hb)
    (by simpa only [Matrix.conjTranspose_mul] using hDs.mul hBs)
  have hdd := rectangularHS_mul_le (D*B) D (mul_nonneg hd hb) (hD.mul hB)
  rw [←Matrix.mul_assoc] at hs
  nlinarith

/-- The actual pair HS estimate follows from four trace coordinates and
one-resolvent norms, with no polynomial degree or physical-size loss. -/
theorem schur_pair_hs_full_of_four_traces (D B : Matrix m m ℂ) (V : Matrix m n ℂ)
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (E η ηs ηt T d b v : ℝ)
    (hD : D.conjTranspose=D) (hη : 0<η) (hT : 0≤T)
    (hs : ηs=η ∨ ηs= -η) (ht : ηt=η ∨ ηt= -η)
    (hd : 0≤d) (hb : 0≤b) (hv : 0≤v)
    (hDb : L2ActionBound D d) (hDs : L2ActionBound D.conjTranspose d)
    (hB : L2ActionBound B b) (hBs : L2ActionBound B.conjTranspose b) (hV : L2ActionBound V v)
    (htrace : ∀ s t : Bool, ‖Matrix.trace
      (schurHermitianResolvent D V H E (if s then -η else η)*B*
        schurHermitianResolvent D V H E (if t then -η else η)*B.conjTranspose)‖≤T) :
    rectangularHS (schurHermitianResolvent D V H E ηs*B*schurHermitianResolvent D V H E ηt) ≤
      d*b*(rectangularHS (schurHermitianResolvent D V H E ηs)+
        rectangularHS (schurHermitianResolvent D V H E ηt)+rectangularHS D)+v^2*(Real.sqrt T/η) := by
  apply (schur_pair_hs_from_full_single D B V _ _ d b v hd hb hv hDb hDs hB hBs hV).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (schur_central_hs_of_four_traces D B V H hH E η ηs ηt T hD hη hT hs ht htrace) (sq_nonneg v)) _

end PolynomialWigner
