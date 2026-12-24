import PolynomialWigner.SchurWordBounds
import PolynomialWigner.MinimalSchurL2

/-! The actual eta and physical-size scales in Lemma 3.5. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Hilbert--Schmidt energy converts to a normalized spectral scale. -/
theorem rectangularHS_le_scale (A : Matrix m n ℂ) (C N Z η : ℝ)
    (hC : 0≤C) (hN : 0≤N) (hZ : 0≤Z) (hη : 0<η)
    (he : entryEnergy A≤C^2*N*Z/η^2) :
    rectangularHS A≤C*Real.sqrt N*Real.sqrt Z/η := by
  unfold rectangularHS
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simpa only [div_pow,mul_pow,Real.sq_sqrt hN,Real.sq_sqrt hZ] using he

/-- Only a fixed internal-dimension factor is lost by passing from scalar HS
energy to the physical block norm. -/
theorem hermitian_schur_physical_energy_scale {d N : ℕ}
    (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs : ℝ) (hη : 0<η) (hηone : η≤1) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (V : Matrix (Fin (d+1) × Fin N) n ℂ) (hD : D.conjTranspose=D)
    (a v M : ℝ) (hDb : L2ActionBound D.conjTranspose a) (hV : L2ActionBound V v)
    (hdiag : ∀ i,‖schurHermitianResolvent D V H E η i i‖≤M) :
    physicalBlockEnergy (physicalBlocks (schurHermitianResolvent D V H E ηs)) ≤
      (d+1:ℝ)^2*(N:ℝ)*(2*a^2+2*v^2*M)/η := by
  have he := hermitian_schur_energy_scale H hH E η ηs hη hηone hs D V hD a v M hDb hV hdiag
  have hb := physicalBlockEnergy_le_internal_card_HS_sq (schurHermitianResolvent D V H E ηs)
  rw [rectangularHS_sq] at hb
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- The one-G physical HS bound consumed by the actual projected source channel. -/
theorem hermitian_schur_physical_hs_scale {d N : ℕ}
    (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η ηs : ℝ) (hη : 0<η) (hηone : η≤1) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (V : Matrix (Fin (d+1) × Fin N) n ℂ) (hD : D.conjTranspose=D)
    (a v M : ℝ) (hM : 0≤M) (hDb : L2ActionBound D.conjTranspose a) (hV : L2ActionBound V v)
    (hdiag : ∀ i,‖schurHermitianResolvent D V H E η i i‖≤M) :
    Real.sqrt (physicalBlockEnergy (physicalBlocks (schurHermitianResolvent D V H E ηs))) ≤
      ((d+1:ℝ)*Real.sqrt (2*a^2+2*v^2*M))*Real.sqrt N/Real.sqrt η := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have he := hermitian_schur_physical_energy_scale H hH E η ηs hη hηone hs D V hD a v M hDb hV hdiag
  simp only [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤2*a^2+2*v^2*M),
    Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt hη.le]
  exact he.trans_eq (by ring)

/-- Positive eta at most one and Z at least one permit absorption of the
single-resolvent scale into the regular two-resolvent scale. -/
theorem single_scale_le_pair_scale (N η Z : ℝ) (hN : 0≤N) (hη : 0<η)
    (hηone : η≤1) (hZ : 1≤Z) :
    Real.sqrt N/Real.sqrt η ≤ Real.sqrt N*Real.sqrt Z/η := by
  have hsη : η≤Real.sqrt η := by
    have hs := Real.sq_sqrt hη.le
    have hn := Real.sqrt_nonneg η
    nlinarith [mul_le_mul_of_nonneg_left hηone hη.le]
  have hsZ : 1≤Real.sqrt Z := (Real.one_le_sqrt).mpr hZ
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hη) hη).mpr
  calc
    Real.sqrt N*η ≤ Real.sqrt N*Real.sqrt η := mul_le_mul_of_nonneg_left hsη (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt N*Real.sqrt Z*Real.sqrt η := by
      nlinarith [mul_le_mul_of_nonneg_left hsZ (mul_nonneg (Real.sqrt_nonneg N) (Real.sqrt_nonneg η))]

theorem zero_scale_le_pair_scale (N η Z : ℝ) (hN : 0≤N) (hη : 0<η)
    (hηone : η≤1) (hZ : 1≤Z) :
    Real.sqrt N ≤ Real.sqrt N*Real.sqrt Z/η := by
  apply (le_div_iff₀ hη).mpr
  exact (mul_le_mul_of_nonneg_left hηone (Real.sqrt_nonneg N)).trans
    (by simpa using mul_le_mul_of_nonneg_left ((Real.one_le_sqrt).mpr hZ) (Real.sqrt_nonneg N))

/-- The numerical scale conversion for the four actual Schur terms. -/
theorem schur_pair_hs_normalized (D B : Matrix m m ℂ) (V : Matrix m n ℂ)
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (E η ηs ηt N Z d b v A₀ A₁ : ℝ)
    (hD : D.conjTranspose=D) (hη : 0<η) (hηone : η≤1) (hN : 0≤N) (hZ : 1≤Z)
    (hs : ηs=η ∨ ηs= -η) (ht : ηt=η ∨ ηt= -η)
    (hd : 0≤d) (hb : 0≤b) (hv : 0≤v) (hA₀ : 0≤A₀) (hA₁ : 0≤A₁)
    (hDb : L2ActionBound D d) (hDs : L2ActionBound D.conjTranspose d)
    (hB : L2ActionBound B b) (hBs : L2ActionBound B.conjTranspose b) (hV : L2ActionBound V v)
    (htrace : ∀ s t : Bool, ‖Matrix.trace
      (schurHermitianResolvent D V H E (if s then -η else η)*B*
        schurHermitianResolvent D V H E (if t then -η else η)*B.conjTranspose)‖≤N*Z)
    (hG : ∀ a, a=η ∨ a= -η → rectangularHS (schurHermitianResolvent D V H E a)≤A₁*Real.sqrt N/Real.sqrt η)
    (hDhs : rectangularHS D≤A₀*Real.sqrt N) :
    rectangularHS (schurHermitianResolvent D V H E ηs*B*schurHermitianResolvent D V H E ηt) ≤
      (d*b*(2*A₁+A₀)+v^2)*Real.sqrt N*Real.sqrt Z/η := by
  have hp := schur_pair_hs_full_of_four_traces D B V H hH E η ηs ηt (N*Z) d b v hD hη
    (mul_nonneg hN (zero_le_one.trans hZ)) hs ht hd hb hv hDb hDs hB hBs hV htrace
  have hscl := single_scale_le_pair_scale N η Z hN hη hηone hZ
  have hzcl := zero_scale_le_pair_scale N η Z hN hη hηone hZ
  have hGa (a : ℝ) (ha : a=η ∨ a= -η) :
      rectangularHS (schurHermitianResolvent D V H E a)≤A₁*(Real.sqrt N*Real.sqrt Z/η) := by
    calc
      _ ≤ A₁*(Real.sqrt N/Real.sqrt η) := by simpa only [mul_div_assoc] using hG a ha
      _ ≤ _ := mul_le_mul_of_nonneg_left hscl hA₁
  have hDa := hDhs.trans (mul_le_mul_of_nonneg_left hzcl hA₀)
  have hr : Real.sqrt (N*Z)=Real.sqrt N*Real.sqrt Z := Real.sqrt_mul hN Z
  rw [hr] at hp
  have hh := add_le_add (add_le_add (hGa ηs hs) (hGa ηt ht)) hDa
  have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg hd hb)
  exact hp.trans ((add_le_add_right hh' _).trans_eq (by ring))

end PolynomialWigner
