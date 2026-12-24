import PolynomialWigner_Paper.SDTerms

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000


def SDMax (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (E : ℝ)
    (b : BoundaryData d) (T : Set ℂ) (M : ℝ) : Prop :=
  ∀ w ∈ T, ∀ i j, ‖((P.evaluate (spectralParameter N E b.sigma w) X)⁻¹) i j‖ ≤ M

variable (W : WignerInput k β Ω μ) (P : Pencil k d) (E : ℝ) (b : BoundaryData d)
theorem sdSize (n : ℕ) (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N, 0 < N → ∀ ω : Ω, ∀ M : ℝ, 1 ≤ M →
      SDMax P (fun i => W.X N i ω) E b T M →
      ∀ w ∈ T, ∀ v : Fin n → ℂ, (∀ j, v j ∈ T) →
      ‖rawSD P W E b N w v ω‖ ≤ A*M^(n+3) ∧
      ‖diagAt P W E b N w v ω‖ ≤ A*M^(n+3)/(N:ℝ) := by
  let Q : ℝ := ∑ r, ∑ a, ∑ c, ‖P.K r a c‖
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hk (r : Fin k) : (∑ a, ∑ c, ‖P.K r a c‖) ≤ Q :=
    Finset.single_le_sum (f:=fun r => ∑ a, ∑ c, ‖P.K r a c‖)
      (fun _ _ => by positivity) (Finset.mem_univ r)
  let B := ‖(b.sigma:ℂ)⁻¹‖*(∑ a, ∑ c, ‖distinguished d a c‖)+‖(b.center:ℂ)‖
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨Z,_,hz,_,hh,_⟩ := compact_guardedSpectralParameter_bounds E _ (sigmaPos b).ne' T ht hoff
  let Q₀ := (∑ a, ∑ c, ‖P.K₀ a c‖)+Z
  have hq : 0 ≤ Q₀ := by unfold Q₀; positivity
  obtain ⟨A,ha,h⟩ := W.correctedScalarLoopExpression_entry_bound (n:=n) P b.sigma Q Q₀ B hQ hq hb hk
  obtain ⟨D,hd,h'⟩ := diagBound W (n:=n) P b.sigma Q B hQ hb hk
  refine ⟨A+D,by positivity,?_⟩
  intro N hn ω M hm hm' w hw v hv
  let U := fun j => microscopicScalarTrace d N E b.sigma (b.U 0 0).re (v j)
  let X := fun i => W.X N i ω
  have hB (j) : ‖(U j).scale‖*(∑ a,∑ c,‖(U j).B a c‖) ≤ B :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hs (j) : ‖(U j).shift‖ ≤ B := by
    change ‖-(b.center:ℂ)‖ ≤ B
    rw [norm_neg]; exact le_add_of_nonneg_left (by positivity)
  have hg (u : ℂ) (hu : u ∈ T) (i j) :
      ‖((P.evaluate (guardedSpectralParameter N E b.sigma u) X)⁻¹) i j‖ ≤ M := by
    rw [guardedSpectralParameter_eq _ _ _ _ hn.ne' (sigmaPos b).ne' (hoff u hu)]
    exact hm' u hu i j
  have := zero_le_one.trans hm
  exact ⟨(h N hn _ U X M hm (P.constant_entry_sum_bound _ Z (hh N w hw)) hB hs (hg w hw)
    (fun j => hg _ (hv j))).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (by positivity)),
    (h' N hn _ U X M hm hB hs (hg w hw) (fun j => hg _ (hv j))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left ha) (by positivity)) (by positivity))⟩

#print axioms sdSize
end PolynomialWigner.Paper45
