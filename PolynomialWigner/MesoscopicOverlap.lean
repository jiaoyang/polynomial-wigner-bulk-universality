import PolynomialWigner.PhysicalSpectralMean
import PolynomialWigner.StochasticClosure
import Mathlib.Data.Matrix.Kronecker

/-! The mesoscopic overlap estimate is controlled by finitely many regular
positive two-resolvent traces. The maximum includes every random eigenvector
label simultaneously. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators NNReal
open MeasureTheory Filter
namespace PolynomialWigner
variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
attribute [local instance] Matrix.normedAddCommGroup

/-- All mixed overlaps of the actual rectangular matrix of lifted vectors. -/
def physicalOverlap (V : Matrix (α × Fin N) (Fin N) ℂ) (i j : Fin N) : Matrix α α ℂ :=
  liftedOverlap (physicalLiftedVector V) i j

theorem physicalOverlap_apply (V : Matrix (α × Fin N) (Fin N) ℂ) (i j : Fin N) (a b : α) :
    physicalOverlap V i j a b = ∑ p, V (a,p) i * star (V (b,p) j) := by
  simp only [physicalOverlap, liftedOverlap, physicalLiftedVector, PiLp.inner_apply,
    RCLike.inner_apply]
  rfl

/-- A regular internal trace is precisely the corresponding entry between
lifted vectors; the reversal of the two labels comes from the trace pairing. -/
theorem physicalOverlap_trace (V : Matrix (α × Fin N) (Fin N) ℂ)
    (B : Matrix α α ℂ) (i j : Fin N) :
    Matrix.trace (B * physicalOverlap V i j) =
      (V.conjTranspose * Matrix.kronecker B (1 : Matrix (Fin N) (Fin N) ℂ) * V) j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    physicalOverlap_apply, Matrix.kronecker, Matrix.kronecker_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro p _
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The positive imaginary-part spectral matrix at the mesoscopic point. -/
def overlapPoissonMatrix (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) : Matrix (α × Fin N) (α × Fin N) ℂ :=
  V * Matrix.diagonal (fun i => ((η / (x i ^ 2 + η ^ 2) : ℝ) : ℂ)) * V.conjTranspose

/-- A normalized positive two-resolvent observable for an internal test. -/
def overlapPositiveTrace (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (B : Matrix α α ℂ) : ℝ :=
  let Q := overlapPoissonMatrix x η V
  let T := Matrix.kronecker B (1 : Matrix (Fin N) (Fin N) ℂ)
  (Matrix.trace (Q*T*Q*T.conjTranspose)).re / (N : ℝ)

/-- The finite deterministic family of regular coordinate tests. -/
def overlapTraceBudget (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (P : Matrix α α ℂ) (a₀ : α) : ℝ :=
  ∑ ab : α × α, |overlapPositiveTrace x η V (regularCoordinate P a₀ ab.1 ab.2)|

theorem overlapTraceBudget_nonneg (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (P : Matrix α α ℂ) (a₀ : α) :
    0 ≤ overlapTraceBudget x η V P a₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The largest centered overlap over the entire mesoscopic spectral window. -/
def mesoscopicOverlapMaximum (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (P : Matrix α α ℂ) (a₀ : α) : ℝ :=
  ((Finset.univ.sup fun ij : Fin N × Fin N =>
    if |x ij.1| ≤ η ∧ |x ij.2| ≤ η then
      ‖physicalOverlap V ij.1 ij.2 -
        ((if ij.1 = ij.2 then 1 else 0 : ℂ) / P a₀ a₀) • P‖₊ else 0 : ℝ≥0) : ℝ)

private theorem le_sum_abs_pair (f : α × α → ℝ) (a b : α) :
    f (a,b) ≤ ∑ ab, |f ab| := by
  apply le_trans (le_abs_self (f (a,b)))
  exact Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ (a,b))

/-- Spectral positivity and finite-coordinate tomography give a bound on
all labels before any probability estimate is taken. -/
theorem mesoscopicOverlapMaximum_sq_le (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (P : Matrix α α ℂ) (a₀ : α)
    (hN : 0 < N) (hη : 0 < η)
    (hphysical : ∀ i j, physicalOverlap V i j a₀ a₀ = if i=j then 1 else 0) :
    (mesoscopicOverlapMaximum x η V P a₀)^2 ≤
      4*(N : ℝ)*η^2*overlapTraceBudget x η V P a₀ := by
  let T := overlapTraceBudget x η V P a₀
  have hT : 0 ≤ T := overlapTraceBudget_nonneg x η V P a₀
  have hNt : 0 < (N : ℝ) := by exact_mod_cast hN
  have hR : 0 ≤ 4*(N : ℝ)*η^2*T := by positivity
  have htrace (a b : α) : overlapPositiveTrace x η V (regularCoordinate P a₀ a b) ≤ T := by
    exact le_sum_abs_pair (fun ab : α × α =>
      overlapPositiveTrace x η V (regularCoordinate P a₀ ab.1 ab.2)) a b
  have hp (i j : Fin N) (hi : |x i|≤η) (hj : |x j|≤η) :
      ‖physicalOverlap V i j - ((if i=j then 1 else 0 : ℂ)/P a₀ a₀) • P‖ ≤
        Real.sqrt (4*(N : ℝ)*η^2*T) := by
    apply regularCoordinate_tomography P _ a₀ _ (hphysical i j) (Real.sqrt_nonneg _)
    intro a b
    rw [physicalOverlap_trace]
    have hh := lifted_overlap_bound_of_trace x hNt hη V
      (Matrix.kronecker (regularCoordinate P a₀ a b) (1 : Matrix (Fin N) (Fin N) ℂ))
      (htrace a b) j i hj hi
    exact (Real.le_sqrt (norm_nonneg _) hR).mpr hh
  have hs : mesoscopicOverlapMaximum x η V P a₀ ≤ Real.sqrt (4*(N : ℝ)*η^2*T) := by
    change ((Finset.univ.sup _) : ℝ≥0) ≤ (⟨Real.sqrt (4*(N : ℝ)*η^2*T),Real.sqrt_nonneg _⟩ : ℝ≥0)
    apply Finset.sup_le
    intro ij _
    by_cases hij : |x ij.1| ≤ η ∧ |x ij.2| ≤ η
    · rw [if_pos hij]
      exact hp ij.1 ij.2 hij.1 hij.2
    · rw [if_neg hij]
      exact zero_le _
  have hn : 0 ≤ mesoscopicOverlapMaximum x η V P a₀ := NNReal.coe_nonneg _
  calc
    _ ≤ (Real.sqrt (4*(N : ℝ)*η^2*T))^2 := pow_le_pow_left₀ hn hs 2
    _ = _ := Real.sq_sqrt hR

/-- Every label pair in the window is controlled by the single maximum. -/
theorem physicalOverlap_le_mesoscopicMaximum (x : Fin N → ℝ) (η : ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (P : Matrix α α ℂ) (a₀ : α)
    (i j : Fin N) (hi : |x i|≤η) (hj : |x j|≤η) :
    ‖physicalOverlap V i j - ((if i=j then 1 else 0 : ℂ)/P a₀ a₀) • P‖ ≤
      mesoscopicOverlapMaximum x η V P a₀ := by
  have hh := Finset.le_sup (f := fun ij : Fin N × Fin N =>
    if |x ij.1|≤η ∧ |x ij.2|≤η then
      ‖physicalOverlap V ij.1 ij.2 -
        ((if ij.1=ij.2 then 1 else 0 : ℂ)/P a₀ a₀) • P‖₊ else 0)
    (Finset.mem_univ (i,j))
  simpa only [if_pos (And.intro hi hj)] using hh

/-- The scale conversion specific to the mesoscopic window in Lemma 4.1. -/
theorem mesoscopic_overlap_scale (n : ℝ) (hn : 0<n) :
    n*(n^(-(2:ℝ)/3))^2 = (n^(-(1:ℝ)/6))^2 := by
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le]
  calc
    _ = n^(1+(-(2:ℝ)/3)*2) := by rw [Real.rpow_add hn,Real.rpow_one]; norm_num
    _ = _ := by norm_num

/-- Lemma 4.1 in simultaneous stochastic form. The assumptions are the
original two-resolvent observables for the fixed regular coordinate tests;
there are no assumptions on individual spectral summands or labels. -/
theorem mesoscopicOverlapMaximum_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ)
    (V : (N : ℕ) → Ω → Matrix (α × Fin N) (Fin N) ℂ)
    (P : Matrix α α ℂ) (a₀ : α)
    (hphysical : ∀ᶠ N in atTop, ∀ ω i j,
      physicalOverlap (V N ω) i j a₀ a₀ = if i=j then 1 else 0)
    (htrace : ∀ a b, StochasticallyDominated μ
      (fun N ω => overlapPositiveTrace (x N ω) ((N:ℝ)^(-(2:ℝ)/3)) (V N ω)
        (regularCoordinate P a₀ a b)) (fun _ => 1)) :
    StochasticallyDominated μ
      (fun N ω => mesoscopicOverlapMaximum (x N ω) ((N:ℝ)^(-(2:ℝ)/3)) (V N ω) P a₀)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
  have hbudget : StochasticallyDominated μ
      (fun N ω => overlapTraceBudget (x N ω) ((N:ℝ)^(-(2:ℝ)/3)) (V N ω) P a₀)
      (fun _ => 1) :=
    stochasticallyDominated_finite_sum_unit _ (fun ab : α × α => (htrace ab.1 ab.2).abs)
  refine stochasticallyDominated_of_sq_le_budget _ _ _ 4 ?_ hbudget ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    exact Real.rpow_pos_of_pos hn _
  · filter_upwards [hphysical,eventually_ge_atTop 1] with N hNphys hN
    intro ω
    have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hh := mesoscopicOverlapMaximum_sq_le (x N ω) ((N:ℝ)^(-(2:ℝ)/3)) (V N ω) P a₀
      (by omega) (Real.rpow_pos_of_pos hNp _) (hNphys ω)
    have ht := overlapTraceBudget_nonneg (x N ω) ((N:ℝ)^(-(2:ℝ)/3)) (V N ω) P a₀
    rw [abs_of_nonneg ht]
    calc
      _ ≤ 4*(N:ℝ)*((N:ℝ)^(-(2:ℝ)/3))^2*
          overlapTraceBudget (x N ω) ((N:ℝ)^(-(2:ℝ)/3)) (V N ω) P a₀ := hh
      _ = _ := by rw [mul_assoc 4, mesoscopic_overlap_scale (N:ℝ) hNp]

end PolynomialWigner
