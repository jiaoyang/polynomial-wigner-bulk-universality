import PolynomialWigner.TraceCuts
import PolynomialWigner.ResolventDerivatives
import PolynomialWigner.EntryExceptional

/-!
# Fixed-support entry stability and zero-entry good events

The size of the support, rather than the ambient matrix dimension, controls
the compressed inverse. This allows a good event for a full matrix to be
transferred to the matrix with one independent entry block set to zero.
-/
noncomputable section
open scoped BigOperators Topology ENNReal NNReal
open MeasureTheory Filter
namespace PolynomialWigner

section MatrixBounds
variable {n : Type*} [Fintype n] [DecidableEq n]
attribute [local instance] Matrix.linftyOpNormedRing
attribute [local instance] Matrix.linftyOpNormedSpace

/-- The infinity operator norm is bounded by a common bound on row sums. -/
theorem matrix_opNorm_le_row_sum (A : Matrix n n ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ C) : ‖A‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  change ((Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ (⟨C, hC⟩ : ℝ≥0)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_sum, coe_nnnorm] using hrow i

/-- Each scalar entry is bounded by the infinity operator norm. -/
theorem matrix_entry_le_opNorm (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  change (↑‖A i j‖₊ : ℝ) ≤ (↑‖A‖₊ : ℝ)
  apply NNReal.coe_le_coe.mpr
  rw [Matrix.linfty_opNNNorm_def]
  exact (Finset.single_le_sum (fun a _ => zero_le ‖A i a‖₊) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))

/-- A matrix supported on a fixed set of columns has no ambient-size norm loss. -/
theorem supported_matrix_opNorm_le (s : Finset n) (A : Matrix n n ℂ)
    (a : ℝ) (ha : 0 ≤ a) (hcol : A * physicalProjection s = A)
    (hentry : ∀ i j, ‖A i j‖ ≤ a) : ‖A‖ ≤ (s.card : ℝ) * a := by
  apply matrix_opNorm_le_row_sum _ _ (mul_nonneg (Nat.cast_nonneg _) ha)
  intro i
  have hz : ∀ j ∉ s, A i j = 0 := by
    intro j hj
    have hh := congrArg (fun M : Matrix n n ℂ => M i j) hcol
    simpa only [mul_physicalProjection_apply, if_neg hj] using hh.symm
  calc
    (∑ j, ‖A i j‖) = ∑ j ∈ s, ‖A i j‖ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro j _ hj
      rw [hz j hj, norm_zero]
    _ ≤ ∑ _j ∈ s, a := Finset.sum_le_sum (fun j _ => hentry i j)
    _ = _ := by simp

/-- Compressing both indices to the support costs only its cardinality. -/
theorem compressed_matrix_opNorm_le (s : Finset n) (G : Matrix n n ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hG : ∀ i j, ‖G i j‖ ≤ C) :
    ‖physicalProjection s * G * physicalProjection s‖ ≤ (s.card : ℝ) * C := by
  apply supported_matrix_opNorm_le s _ C hC
  · rw [mul_assoc, physicalProjection_idempotent]
  · intro i j
    rw [mul_physicalProjection_apply, physicalProjection_mul_apply]
    split_ifs <;> first | exact hG i j | simpa using hC

/-- Smallness of the actual compressed Woodbury operator follows from entry
bounds and fixed support, with no factor of the matrix size. -/
theorem compressed_perturbation_small (s : Finset n) (G V : Matrix n n ℂ)
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hG : ∀ i j, ‖G i j‖ ≤ C) (hV : ∀ i j, ‖V i j‖ ≤ a)
    (hVP : V * physicalProjection s = V)
    (hsmall : (s.card : ℝ)^2 * C * a ≤ 1 / 2) :
    ‖physicalProjection s * G * physicalProjection s * V‖ ≤ 1 / 2 := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (compressed_matrix_opNorm_le s G C hC hG)
    (supported_matrix_opNorm_le s V a ha hVP hV) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hC)).trans
  convert hsmall using 1 <;> ring

/-- Fixed-support perturbations preserve entry bounds without a power of
the ambient matrix dimension. -/
theorem supported_inverse_entry_difference_le [Nonempty n]
    (s : Finset n) (L G V H : Matrix n n ℂ) (C a : ℝ)
    (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hGinv : G * L = 1) (hHinv : (L - V) * H = 1)
    (hVP : V * physicalProjection s = V) (hPV : physicalProjection s * V = V)
    (hG : ∀ i j, ‖G i j‖ ≤ C) (hV : ∀ i j, ‖V i j‖ ≤ a)
    (hsmall : (s.card : ℝ)^2 * C * a ≤ 1 / 2) (i j : n) :
    ‖H i j - G i j‖ ≤ 2 * (s.card : ℝ)^3 * C^2 * a := by
  letI : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  let P : Matrix n n ℂ := physicalProjection s
  let T := P * G * P * V
  have hT : ‖T‖ ≤ 1 / 2 :=
    compressed_perturbation_small s G V C a hC ha hG hV hVP hsmall
  have hTlt : ‖T‖ < 1 := hT.trans_lt (by norm_num)
  have hunit : IsUnit (1 - T) := ⟨Units.oneSub T hTlt, Units.val_oneSub T hTlt⟩
  let Q := Ring.inverse (1 - T)
  have hQ : ‖Q‖ ≤ 2 := norm_inverse_one_sub_le_two T hT
  have hupdate := supported_inverse_update L G P V Q H hGinv hHinv hVP hPV
    (Ring.inverse_mul_cancel _ hunit)
  have hdiff : H - G = (G * P) * (V * Q) * (P * G) := by
    rw [hupdate]
    noncomm_ring
  have hVQ : ∀ k l, ‖(V * Q) k l‖ ≤ 2 * (s.card : ℝ) * a := by
    intro k l
    apply (matrix_entry_le_opNorm _ k l).trans
    calc
      ‖V * Q‖ ≤ ‖V‖ * ‖Q‖ := norm_mul_le _ _
      _ ≤ ((s.card : ℝ) * a) * 2 :=
        mul_le_mul (supported_matrix_opNorm_le s V a ha hVP hV) hQ
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ha)
      _ = _ := by ring
  have heq := congrArg (fun A : Matrix n n ℂ => A i j) hdiff
  change H i j - G i j = _ at heq
  rw [heq]
  apply (norm_supported_correction_entry_le s G (V * Q) i j C
    (2 * (s.card : ℝ) * a) hC (by positivity)
    (fun k _ => hG i k) (fun l _ => hG l j) (fun k _ l _ => hVQ k l)).trans
  exact le_of_eq (by ring)

/-- A convenient doubled-entry good-event bound. -/
theorem supported_inverse_entry_le_twice [Nonempty n]
    (s : Finset n) (L G V H : Matrix n n ℂ) (C a : ℝ)
    (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hGinv : G * L = 1) (hHinv : (L - V) * H = 1)
    (hVP : V * physicalProjection s = V) (hPV : physicalProjection s * V = V)
    (hG : ∀ i j, ‖G i j‖ ≤ C) (hV : ∀ i j, ‖V i j‖ ≤ a)
    (hsmall : (s.card : ℝ)^2 * C * a ≤ 1 / 2)
    (hcorrection : 2 * (s.card : ℝ)^3 * C * a ≤ 1) :
    ∀ i j, ‖H i j‖ ≤ 2 * C := by
  intro i j
  have hd := supported_inverse_entry_difference_le s L G V H C a hC ha
    hGinv hHinv hVP hPV hG hV hsmall i j
  have hc : 2 * (s.card : ℝ)^3 * C^2 * a ≤ C := by
    nlinarith [mul_le_mul_of_nonneg_right hcorrection hC]
  calc
    ‖H i j‖ ≤ ‖H i j - G i j‖ + ‖G i j‖ := by
      calc
        _ = ‖(H i j - G i j) + G i j‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    _ ≤ C + C := add_le_add (hd.trans hc) (hG i j)
    _ = 2 * C := by ring

/-- A bound at the frozen zero-entry configuration controls the entire
replacement box, including both real coordinates of the same entry. -/
theorem supported_inverse_replacement_box [Nonempty n]
    {ι : Type*} (s : Finset n) (L G : Matrix n n ℂ)
    (V H : ι → Matrix n n ℂ) (box : Set ι) (C a : ℝ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hGinv : G * L = 1)
    (hHinv : ∀ x ∈ box, (L - V x) * H x = 1)
    (hVP : ∀ x ∈ box, V x * physicalProjection s = V x)
    (hPV : ∀ x ∈ box, physicalProjection s * V x = V x)
    (hG : ∀ i j, ‖G i j‖ ≤ C)
    (hV : ∀ x ∈ box, ∀ i j, ‖V x i j‖ ≤ a)
    (hsmall : (s.card : ℝ)^2 * C * a ≤ 1 / 2)
    (hcorrection : 2 * (s.card : ℝ)^3 * C * a ≤ 1) :
    ∀ x ∈ box, ∀ i j, ‖H x i j‖ ≤ 2 * C := by
  intro x hx
  exact supported_inverse_entry_le_twice s L G (V x) (H x) C a hC ha hGinv
    (hHinv x hx) (hVP x hx) (hPV x hx) hG (hV x hx) hsmall hcorrection

/-- The zero-entry exceptional event is contained in the original
exceptional event together with the large perturbation event. -/
theorem supported_inverse_bad_event_measure [Nonempty n]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset n) (L G V H : Ω → Matrix n n ℂ) (A : Set Ω) (C a : ℝ)
    (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hGinv : ∀ ω, G ω * L ω = 1) (hHinv : ∀ ω, (L ω - V ω) * H ω = 1)
    (hVP : ∀ ω, V ω * physicalProjection s = V ω)
    (hPV : ∀ ω, physicalProjection s * V ω = V ω)
    (hV : ∀ ω ∈ A, ∀ i j, ‖V ω i j‖ ≤ a)
    (hsmall : (s.card : ℝ)^2 * C * a ≤ 1 / 2)
    (hcorrection : 2 * (s.card : ℝ)^3 * C * a ≤ 1) :
    μ {ω | ¬∀ i j, ‖H ω i j‖ ≤ 2 * C} ≤
      μ {ω | ¬∀ i j, ‖G ω i j‖ ≤ C} + μ Aᶜ := by
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hA : ω ∈ A
  · left
    intro hg
    exact hω (supported_inverse_entry_le_twice s (L ω) (G ω) (V ω) (H ω) C a
      hC ha (hGinv ω) (hHinv ω) (hVP ω) (hPV ω) hg (hV ω hA) hsmall hcorrection)
  · exact Or.inr hA

/-- For actual Wigner entries the extra probability cost is derived from
the prescribed entry moments. The frozen matrix is not assigned an
independent high-probability hypothesis. -/
theorem WignerInput.zero_entry_bad_probability [Nonempty n]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {β : Beta} (W : WignerInput k β Ω μ)
    (N : ℕ) (hN : 0 < N) (r : Fin k) (u v : Fin N)
    (s : Finset n) (L G V H : Ω → Matrix n n ℂ) (C K T : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hT : 0 < T)
    (hGinv : ∀ ω, G ω * L ω = 1) (hHinv : ∀ ω, (L ω - V ω) * H ω = 1)
    (hVP : ∀ ω, V ω * physicalProjection s = V ω)
    (hPV : ∀ ω, physicalProjection s * V ω = V ω)
    (hV : ∀ ω i j, ‖V ω i j‖ ≤ K * ‖W.X N r ω u v‖)
    (hsmall : (s.card : ℝ)^2 * C * (K * ((Real.sqrt N)⁻¹ * T)) ≤ 1 / 2)
    (hcorrection : 2 * (s.card : ℝ)^3 * C * (K * ((Real.sqrt N)⁻¹ * T)) ≤ 1)
    (p : ℕ) :
    μ {ω | ¬∀ i j, ‖H ω i j‖ ≤ 2 * C} ≤
      μ {ω | ¬∀ i j, ‖G ω i j‖ ≤ C} +
        ENNReal.ofReal (W.entryMomentConstant p / T ^ p) := by
  have hb := supported_inverse_bad_event_measure μ s L G V H
    {ω | ‖W.X N r ω u v‖ ≤ (Real.sqrt N)⁻¹ * T}
    C (K * ((Real.sqrt N)⁻¹ * T)) hC (by positivity) hGinv hHinv hVP hPV
    (fun ω hω i j => (hV ω i j).trans (mul_le_mul_of_nonneg_left hω hK))
    hsmall hcorrection
  apply hb.trans
  apply add_le_add_left
  convert W.entry_large_probability N hN r u v p T hT using 1
  congr 1
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]

end MatrixBounds
end PolynomialWigner
