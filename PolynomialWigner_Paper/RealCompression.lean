import PolynomialWigner_Paper.MeasurableWindow
import PolynomialWigner_Paper.LiftEquation

noncomputable section
open Matrix Filter Topology
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p)
    (X Y : Fin k → Matrix (Fin N) (Fin N) ℂ)
set_option maxHeartbeats 1800000
open Pencil.PolynomialSchurRealization

def vary (r : Fin k) (a b : Fin N) (t : ℝ) : Fin k → Matrix (Fin N) (Fin N) ℂ :=
  fun l i j => X l i j + if l=r ∧ i=a ∧ j=b then (t:ℂ) else 0

def perturb (K : InternalMatrix d) (a b : Fin N) :
    Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ :=
  fun i j => if i.2=a ∧ j.2=b then K i.1 j.1 else 0

omit [DecidableEq κ] in
theorem varyDiff (r : Fin k) (a b : Fin N) (t : ℝ) :
    P.evaluate 0 X - P.evaluate 0 (vary X r a b t) = (t:ℂ) • perturb (P.K r) a b := by
  ext ⟨u,i⟩ ⟨v,j⟩
  by_cases ha : i=a <;> by_cases hb : j=b <;>
    simp [Pencil.evaluate,vary,perturb,ha,hb,mul_add,mul_ite,Finset.sum_add_distrib]
  ring

theorem realCompression (hp : SelfAdjointPolynomial p) (hr : RealCoefficients p)
    (hX : ∀ r, (X r)ᴴ=X r) (hR : ∀ r i j, star (X r i j)=X r i j)
    (r : Fin k) (a b i j : Fin N) :
    let C := (S.schurLift X)ᴴ * perturb (P.K r) a b * S.schurLift X
    star (C i j) = C i j := by
  let Y : ℝ → Fin k → Matrix (Fin N) (Fin N) ℂ := vary X r a b
  let C := fun t => ((S.schurLift X)ᴴ * perturb (P.K r) a b * S.schurLift (Y t)) i j
  have hc : Continuous Y := by
    apply continuous_pi
    intro l
    apply continuous_matrix
    intro u v
    simp only [Y,vary]
    split <;> fun_prop
  have ht : Continuous C :=
    (continuous_const.matrix_mul ((liftContinuous (N:=N) S).comp hc)).matrix_elem i j
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), star (C t) = C t := by
    filter_upwards [self_mem_nhdsWithin] with t hn
    have hn' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show t ≠ 0 from hn)
    have hy : ∀ l u v, star (Y t l u v) = Y t l u v := by
      intro l u v
      unfold Y vary
      split <;> simp [hR]
    have h := liftDifference S X (Y t) hp hX
    rw [show Y t = vary X r a b t from rfl,varyDiff,Matrix.mul_smul,Matrix.smul_mul] at h
    have hh : (t:ℂ)*C t = evalMatrix p X i j - evalMatrix p (Y t) i j :=
      congrArg (fun A => A i j) h
    apply mul_left_cancel₀ hn'
    calc
      _ = star ((t:ℂ)*C t) := by simp [mul_comm]
      _ = _ := by rw [hh,star_sub,hr.evalMatrix_real X hR,hr.evalMatrix_real _ hy]
  have hm := ht.continuousWithinAt (s:={(0:ℝ)}ᶜ) (x:=0)
  have h : star (C 0) = C 0 := tendsto_nhds_unique_of_eventuallyEq hm.star hm he
  have h0 : Y 0 = X := by ext; simp [Y,vary]
  unfold C at h
  rw [h0] at h
  exact h

#print axioms realCompression
end PolynomialWigner.Paper45
