import PolynomialWigner_Paper.RealCompression
import PolynomialWigner.SpectralContractionErrors

noncomputable section
open Matrix Filter Topology
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p)
    (X Y : Fin k → Matrix (Fin N) (Fin N) ℂ)
set_option maxHeartbeats 1800000
open Pencil.PolynomialSchurRealization

def coupling (K : InternalMatrix d) (V : Matrix (Fin (d+1) × Fin N) (Fin N) ℂ)
    (a b i j : Fin N) :=
  ∑ u, ∑ v, star (V (u,a) i)*K u v*V (v,b) j

def RealCoupling (K : InternalMatrix d) (V : Matrix (Fin (d+1) × Fin N) (Fin N) ℂ) :=
  ∀ a b i j, star (coupling K V a b i j) = coupling K V a b i j

theorem realCoupling (hp : SelfAdjointPolynomial p) (hr : RealCoefficients p)
    (hX : ∀ r, (X r)ᴴ=X r) (hR : ∀ r i j, star (X r i j)=X r i j)
    (U : Matrix (Fin N) (Fin N) ℂ) (hu : ∀ i j, star (U i j)=U i j)
    (r : Fin k) : RealCoupling (P.K r) (S.schurLift X * U) := by
  intro a b i j
  let K := perturb (P.K r) a b
  let V := S.schurLift X
  have hU : ∀ i j, star (Uᴴ i j)=Uᴴ i j := by simp [hu]
  have h := matrix_mul_entrywise_real _ U (matrix_mul_entrywise_real Uᴴ (Vᴴ*K*V) hU
    (realCompression S X hp hr hX hR r a b)) hu i j
  have he : coupling (P.K r) (V*U) a b i j = (Uᴴ*(Vᴴ*K*V)*U) i j := by
    have he' : Uᴴ*(Vᴴ*K*V)*U = (V*U)ᴴ*K*(V*U) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [he',Matrix.mul_assoc,Matrix.mul_apply]
    simp only [Fintype.sum_prod_type,Matrix.conjTranspose_apply,Matrix.mul_apply,K,perturb,
      ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,Finset.mul_sum,mul_zero]
    simp [coupling,ite_and,Finset.mul_sum,mul_assoc,Matrix.mul_apply]
  rw [he]
  exact h

theorem shuffle5 {m n : Type*} [Fintype m] [Fintype n] (f : m → n → m → m → n → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) =
    ∑ b, ∑ d, ∑ e, ∑ a, ∑ c, f a b c d e := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
    arg 2; ext d
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]

#print axioms realCoupling
end PolynomialWigner.Paper45
