import PolynomialWigner_Paper.CorrectionBasis

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000


def invGap (x : Fin N → ℝ) (z : ℂ) (i : Fin N) := ((x i : ℂ)-z)⁻¹
def pole (x : Fin N → ℝ) (z : ℂ) (i : Fin N) := (N:ℂ)⁻¹ * invGap x z i
def secondPole (x : Fin N → ℝ) (z : ℂ) (σ : ℝ) (i : Fin N) := pole x z i ^ 2 / (σ:ℂ)

def overlapTrace (P : Pencil k d) (V : Lifted d N) (t : Bool) (i j : Fin N) :=
  trace (varianceMap P.K (physicalOverlap V i j) *
    (if t then physicalOverlap V i j else physicalOverlap V j i))

def spectralForm (P : Pencil k d) (V : Lifted d N) (t : Bool) (f g : Fin N → ℂ) :=
  ∑ i, ∑ j, (f i*g j)*overlapTrace P V t i j

def transTerm (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :=
  P.scalarTransposeContraction (P.physicalResolvent z X)

def pairTerm (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (σ : ℝ) (z w : ℂ) :=
  P.scalarInteraction .two (σ:ℂ) (P.physicalResolvent z X) (P.physicalResolvent w X)

theorem transExpand (V : Lifted d N) (x : Fin N → ℝ) :
    spectralForm P V true (pole x z) (pole x z) =
    (N:ℂ)⁻¹^2*∑ i, ∑ j, (invGap x z i*invGap x z j)*
      trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V i j) := by
  simp only [spectralForm,overlapTrace,pole,if_true,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pairExpand (V : Lifted d N) (x : Fin N → ℝ) (σ : ℝ) :
    spectralForm P V false (pole x z) (secondPole x w σ) =
    (2/(Beta.two.value*(N:ℂ)^3*(σ:ℂ)))*∑ i, ∑ j, (invGap x z i*invGap x w j^2)*
      trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V j i) := by
  simp only [spectralForm,overlapTrace,secondPole,pole,Bool.false_eq_true,if_false,Finset.mul_sum,
    Beta.value,div_eq_mul_inv,_root_.mul_inv_rev,inv_pow]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def transCost (P : Pencil k d) (B : ℝ) :=
  ((d+1:ℕ):ℝ)*partialTransposeBound (Fin (d+1)) B*B*(∑ r, ‖P.K r‖^2) +
    2*partialTransposeBound (Fin (d+1)) B*B^2*(∑ r, ‖P.K r‖^2)

def pairBgCost (P : Pencil k d) (B σ : ℝ) :=
  (∑ r, internalTraceBound (P.K r) B * ‖P.K r‖ * B^2) / σ

theorem action_of_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℂ} (ha : ‖A‖ ≤ C) : L2ActionBound A C := fun x =>
  (l2ActionBound_opNorm A x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ha 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem pairScale (N : ℕ) {σ : ℝ} (hs : 0 < σ) :
    ‖2/(Beta.two.value*(N:ℂ)^3*(σ:ℂ))‖ = (N:ℝ)⁻¹^3 / σ := by
  rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hs,Beta.value]
  norm_num [div_eq_mul_inv,_root_.mul_inv_rev,inv_pow]
  ring

end PolynomialWigner.Paper45
