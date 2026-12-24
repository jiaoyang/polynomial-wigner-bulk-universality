import PolynomialWigner.LoopEquations
import PolynomialWigner.PolynomialExponentialSeparation

/-! Actual polynomial factors of the pole-cleared beta=2 branches along
complex affine lines. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PolynomialWigner.CMS

def affinePoint {d : ℕ} (z v : Point d) (w : ℂ) : Point d := fun j => z j+v j*w

def affineCoordinatePolynomial {d : ℕ} (z v : Point d) (j : Fin d) : Polynomial ℂ :=
  Polynomial.C (z j)+Polynomial.C (v j)*Polynomial.X

@[simp] theorem eval_affineCoordinatePolynomial {d : ℕ} (z v : Point d) (j : Fin d) (w : ℂ) :
    (affineCoordinatePolynomial z v j).eval w=affinePoint z v w j := by
  simp [affineCoordinatePolynomial,affinePoint]

def clearedOriginalBranch {n m : ℕ} (σ : Fin (n+m) → Sign) (z : Point (n+m)) : ℂ :=
  combinedGauge n m z*clearedSolution σ z

theorem vandermonde_mul_originalBranch {n m : ℕ} (σ : Fin (n+m) → Sign)
    {z : Point (n+m)} (hz : CollisionFree z) :
    vandermonde z*originalBranch (n:=n) (m:=m) σ z=clearedOriginalBranch (n:=n) (m:=m) σ z := by
  unfold originalBranch clearedOriginalBranch
  rw [mul_left_comm,vandermonde_mul_explicitSolution σ hz]

def clearedOriginalPolynomial {n m : ℕ} (σ : Fin (n+m) → Sign) (z v : Point (n+m)) : Polynomial ℂ :=
  Polynomial.C (Complex.exp (phase σ z)) *
    (∏i : Fin n, ∏a : Fin m,
      (affineCoordinatePolynomial z v (Fin.castAdd m i)-
        affineCoordinatePolynomial z v (Fin.natAdd n a))) *
    (∏p ∈ samePairs σ, (affineCoordinatePolynomial z v p.1-affineCoordinatePolynomial z v p.2))

theorem eval_clearedOriginalPolynomial {n m : ℕ} (σ : Fin (n+m) → Sign)
    (z v : Point (n+m)) (w : ℂ) :
    (clearedOriginalPolynomial (n:=n) (m:=m) σ z v).eval w=
      Complex.exp (phase σ z)*combinedGauge n m (affinePoint z v w)*
        (∏p ∈ samePairs σ, (affinePoint z v w p.1-affinePoint z v w p.2)) := by
  simp [clearedOriginalPolynomial,combinedGauge,blockFunction,mixedVandermonde,
    Polynomial.eval_prod]

theorem phase_affinePoint {d : ℕ} (σ : Fin d → Sign) (z v : Point d) (w : ℂ) :
    phase σ (affinePoint z v w)=phase σ z+phase σ v*w := by
  simp only [phase,affinePoint,mul_add,Finset.sum_add_distrib]
  simp only [← mul_assoc,← Finset.sum_mul]

theorem clearedOriginalBranch_affinePoint {n m : ℕ} (σ : Fin (n+m) → Sign)
    (z v : Point (n+m)) (w : ℂ) :
    clearedOriginalBranch (n:=n) (m:=m) σ (affinePoint z v w)=
      Complex.exp (phase σ v*w)*(clearedOriginalPolynomial (n:=n) (m:=m) σ z v).eval w := by
  rw [eval_clearedOriginalPolynomial,clearedOriginalBranch,clearedSolution,phase_affinePoint,Complex.exp_add]
  ring

def verticalCoordinateDirection {d : ℕ} (k : Fin d) (η : Sign) : Point d :=
  Pi.single k (Complex.I*signValue η)

theorem phase_verticalCoordinateDirection {d : ℕ} (σ : Fin d → Sign) (k : Fin d) (η : Sign) :
    phase σ (verticalCoordinateDirection k η)=if σ k=η then -1 else 1 := by
  have hs : (∑j, signValue (σ j)*verticalCoordinateDirection k η j)=
      signValue (σ k)*(Complex.I*signValue η) := by
    rw [Finset.sum_eq_single k]
    · simp [verticalCoordinateDirection]
    · intro j _ hj
      simp [verticalCoordinateDirection,Pi.single_eq_of_ne hj]
    · simp
  rw [phase,hs]
  cases hσ : σ k <;> cases η <;> simp [hσ,signValue]

/-- Grouping a fixed coordinate's two exponential signs produces genuine
complex polynomials, not asymptotic coefficient placeholders. -/
def coordinateSignPolynomial {n m : ℕ} (c : (Fin (n+m) → Sign) → ℂ)
    (z : Point (n+m)) (k : Fin (n+m)) (η : Sign) (matching : Bool) : Polynomial ℂ :=
  ∑σ ∈ Finset.univ.filter (fun σ => decide (σ k=η)=matching),
    Polynomial.C (c σ)*clearedOriginalPolynomial (n:=n) (m:=m) σ z (verticalCoordinateDirection k η)

theorem clearedOriginal_sum_vertical {n m : ℕ} (c : (Fin (n+m) → Sign) → ℂ)
    (z : Point (n+m)) (k : Fin (n+m)) (η : Sign) (w : ℂ) :
    (∑σ, c σ*clearedOriginalBranch (n:=n) (m:=m) σ (affinePoint z (verticalCoordinateDirection k η) w))=
      Complex.exp w*(coordinateSignPolynomial (n:=n) (m:=m) c z k η false).eval w+
        Complex.exp (-w)*(coordinateSignPolynomial (n:=n) (m:=m) c z k η true).eval w := by
  classical
  simp only [coordinateSignPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C]
  rw [Finset.mul_sum,Finset.mul_sum]
  symm
  rw [add_comm]
  convert (Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Fin (n+m) → Sign => σ k=η)
    (fun σ => c σ*clearedOriginalBranch (n:=n) (m:=m) σ (affinePoint z (verticalCoordinateDirection k η) w))) using 1
  congr 1
  · apply Finset.sum_congr
    · ext σ
      simp
    · intro σ hσ
      have he : σ k=η := by simpa using (Finset.mem_filter.mp hσ).2
      rw [clearedOriginalBranch_affinePoint,phase_verticalCoordinateDirection,if_pos he,neg_one_mul]
      ring
  · apply Finset.sum_congr
    · ext σ
      simp
    · intro σ hσ
      have he : σ k≠η := by simpa using (Finset.mem_filter.mp hσ).2
      rw [clearedOriginalBranch_affinePoint,phase_verticalCoordinateDirection,if_neg he,one_mul]
      ring

def affineVandermondePolynomial {d : ℕ} (z v : Point d) : Polynomial ℂ :=
  ∏p ∈ allPairs d, (affineCoordinatePolynomial z v p.1-affineCoordinatePolynomial z v p.2)

@[simp] theorem eval_affineVandermondePolynomial {d : ℕ} (z v : Point d) (w : ℂ) :
    (affineVandermondePolynomial z v).eval w=vandermonde (affinePoint z v w) := by
  simp [affineVandermondePolynomial,vandermonde,Polynomial.eval_prod]

theorem clearedOriginal_wrong_sum_vertical {n m : ℕ} (c : (Fin (n+m) → Sign) → ℂ)
    (z : Point (n+m)) (k : Fin (n+m)) (η : Sign) (w : ℂ) :
    (∑σ ∈ Finset.univ.filter (fun σ => σ k≠η),
      c σ*clearedOriginalBranch (n:=n) (m:=m) σ (affinePoint z (verticalCoordinateDirection k η) w))=
      Complex.exp w*(coordinateSignPolynomial (n:=n) (m:=m) c z k η false).eval w := by
  classical
  simp only [coordinateSignPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,
    Finset.mul_sum]
  apply Finset.sum_congr
  · ext σ
    simp
  · intro σ hσ
    have hne : σ k≠η := by simpa using (Finset.mem_filter.mp hσ).2
    rw [clearedOriginalBranch_affinePoint,phase_verticalCoordinateDirection,if_neg hne,one_mul]
    ring

end PolynomialWigner.CMS
