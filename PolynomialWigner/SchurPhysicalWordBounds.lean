import PolynomialWigner.SchurTripleBounds
import PolynomialWigner.PhysicalLiftL2

/-! Fixed constants for the actual physical pair and triple words. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def schurRowConstant (a v M : ℝ) : ℝ := 2*a^2+2*v^2*M

def schurPairHSConstant (d : ℕ) (a b v M : ℝ) : ℝ :=
  a*b*(2*Real.sqrt ((d+1:ℝ)*schurRowConstant a v M)+Real.sqrt ((d+1:ℝ)*a^2))+v^2

def schurOperatorConstant (a v : ℝ) : ℝ := 2*(a+v^2)

variable {n : Type*} [Fintype n] [DecidableEq n] {d N : ℕ}
variable (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (D : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (V : Matrix (Fin (d+1) × Fin N) n ℂ)
    (E η a v M : ℝ) (hη : 0<η) (hηone : η≤1) (hM : 0≤M)
    (hD : D.conjTranspose=D) (hDb : L2ActionBound D a) (hDs : L2ActionBound D.conjTranspose a)
    (hV : L2ActionBound V v) (hVs : L2ActionBound V.conjTranspose v)
    (hdiag : ∀ i,‖schurHermitianResolvent D V H E η i i‖≤M)

include hH hη hηone hM hD hDs hV hdiag in
theorem schur_full_single_hs_scale (ηs : ℝ) (hs : ηs=η ∨ ηs= -η) :
    rectangularHS (schurHermitianResolvent D V H E ηs) ≤
      Real.sqrt ((d+1:ℝ)*schurRowConstant a v M)*Real.sqrt N/Real.sqrt η := by
  have he := hermitian_schur_energy_scale H hH E η ηs hη hηone hs D V hD a v M hDs hV hdiag
  unfold rectangularHS
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [div_pow,mul_pow,Real.sq_sqrt (by unfold schurRowConstant; positivity : 0≤(d+1:ℝ)*schurRowConstant a v M),
    Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt hη.le]
  apply he.trans_eq
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,schurRowConstant]
  ring

include hDs in
theorem schur_background_hs_scale :
    rectangularHS D≤Real.sqrt ((d+1:ℝ)*a^2)*Real.sqrt N := by
  have he := entryEnergy_le_card_action D a hDs
  unfold rectangularHS
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0≤(d+1:ℝ)*a^2),Real.sq_sqrt (Nat.cast_nonneg N)]
  apply he.trans_eq
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

include hH hη hηone hM hD hDb hDs hV hdiag in
/-- The pair HS estimate has the article's exact N and eta powers, with only
original diagonal and four-sign trace estimates as analytic input. -/
theorem schur_full_pair_hs_scale (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (b Z ηs ηt : ℝ) (ha : 0≤a) (hb : 0≤b) (hv : 0≤v) (hZ : 1≤Z)
    (hs : ηs=η ∨ ηs= -η) (ht : ηt=η ∨ ηt= -η)
    (hB : L2ActionBound B b) (hBs : L2ActionBound B.conjTranspose b)
    (htrace : ∀ s t : Bool,‖Matrix.trace
      (schurHermitianResolvent D V H E (if s then -η else η)*B*
        schurHermitianResolvent D V H E (if t then -η else η)*B.conjTranspose)‖≤(N:ℝ)*Z) :
    rectangularHS (schurHermitianResolvent D V H E ηs*B*schurHermitianResolvent D V H E ηt) ≤
      schurPairHSConstant d a b v M*Real.sqrt N*Real.sqrt Z/η := by
  exact schur_pair_hs_normalized D B V H hH E η ηs ηt N Z a b v
    (Real.sqrt ((d+1:ℝ)*a^2)) (Real.sqrt ((d+1:ℝ)*schurRowConstant a v M))
    hD hη hηone (Nat.cast_nonneg N) hZ hs ht ha hb hv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hDb hDs hB hBs hV htrace
    (fun ηs hs=>schur_full_single_hs_scale H hH D V E η a v M hη hηone hM hD hDs hV hdiag ηs hs)
    (schur_background_hs_scale D a hDs)

/-- Squaring an actual full HS estimate gives the physical cut energy. -/
theorem physical_energy_of_hs_scale (A : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (C Z η : ℝ) (hC : 0≤C) (hZ : 0≤Z) (hη : 0<η)
    (hA : rectangularHS A≤C*Real.sqrt N*Real.sqrt Z/η) :
    physicalBlockEnergy (physicalBlocks A)≤((d+1:ℝ)*C^2)*(N:ℝ)*Z/η^2 := by
  have he := physicalBlockEnergy_le_internal_card_HS_sq A
  have hs := pow_le_pow_left₀ (rectangularHS_nonneg A) hA 2
  apply he.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_eq _)
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one,div_pow,mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt hZ]
  ring

end PolynomialWigner
