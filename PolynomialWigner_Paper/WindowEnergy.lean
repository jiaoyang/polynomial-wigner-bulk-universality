import PolynomialWigner_Paper.MicroBounds
import PolynomialWigner.PolynomialSchurMicroscopicDecomposition

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

abbrev Lifted (d N : ℕ) := Matrix (Ix d N) (Fin N) ℂ

def dev (b : BoundaryData d) (V : Lifted d N) (i j : Fin N) :=
  physicalOverlap V i j - ((if i=j then 1 else 0 : ℂ) / b.P 0 0) • b.P

def win (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N) :=
  windowError (fun i => x i-E) (etaStar N) V b.P 0

def devSize (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N) (i : Fin N) :=
  if |x i-E| ≤ etaStar N then ‖dev b V i i‖ else 0

theorem diagEnergy (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N) :
    ∑ i, devSize x E b V i ^ 2 ≤ win x E b V := by
  unfold win windowError
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  have hn (j : Fin N) :
      0 ≤ if |x i-E| ≤ etaStar N ∧ |x j-E| ≤ etaStar N then overlapHSSq (dev b V j i) else 0 := by
    split
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_rfl
  apply le_trans _ (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))
  simp only [devSize,and_self]
  split
  · exact (pow_le_pow_left₀ (norm_nonneg (dev b V i i)) (euclidean_le_hs (dev b V i i)) 2).trans_eq (rectangularHS_sq _)
  · simp

theorem winNonneg (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N) :
    0 ≤ win x E b V := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (diagEnergy x E b V)

theorem diagPair (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N)
    (u : Fin N → ℝ) {A : ℝ} (ha : 0 ≤ A) (hu : ∑ i, u i ^2 ≤ A^2) :
    ∑ i, u i * devSize x E b V i ≤ A*Real.sqrt (win x E b V) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (winNonneg _ _ _ _)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hu (diagEnergy _ _ _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem densityReal (b : BoundaryData d) :
    (b.sigma:ℂ) = b.P 0 0 ∧ ((b.U 0 0).re:ℂ) = b.U 0 0 := by
  have aux (B : InternalMatrix d) (hb : Bᴴ=B) : ((B 0 0).re:ℂ) = B 0 0 := by
    have h := congrArg (fun A => (A 0 0).im) hb
    simp only [conjTranspose_apply,Complex.star_def,Complex.conj_im] at h
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
  exact ⟨aux _ b.hermitianP,aux _ b.hermitianU⟩

theorem devDiag (b : BoundaryData d) (V : Lifted d N) (i : Fin N) :
    dev b V i i = physicalSpectralWeight V i - (b.sigma:ℂ)⁻¹ • b.P := by
  rw [dev,if_pos rfl,one_div,(densityReal b).1,physicalSpectralWeight_eq_overlap]
  rfl

theorem devGlobal (b : BoundaryData d) (V : Lifted d N) (hg : GlobalBounds V C) (i : Fin N) :
    ‖dev b V i i‖ ≤ C + ‖b.P‖ / b.sigma := by
  rw [dev,if_pos rfl,one_div,← (densityReal b).1]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sigmaPos b),
    inv_mul_eq_div]
  exact add_le_add (hg.2.2 i) le_rfl

#print axioms diagEnergy
end PolynomialWigner.Paper45
