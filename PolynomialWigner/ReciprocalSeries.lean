import PolynomialWigner.WordSeries
import PolynomialWigner.CoefficientSymmetry
import PolynomialWigner.HermitianHankel

/-! The reciprocal feedback realization has the actual inverse word series,
and inherits conjugate-reversal symmetry from the polynomial. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- The state associated with a nonempty FM word; the empty word has zero state. -/
def fmWordState (N : ι → Module.End ℂ V) (b : ι → V) : List ι → V
  | [] => 0
  | r :: w => by
    classical
    exact if w = [] then b r else N r (fmWordState N b w)

/-- The strictly nonconstant part of an FM transfer series. -/
def fmWordSeries (N : ι → Module.End ℂ V) (b : ι → V)
    (c : V →ₗ[ℂ] ℂ) (w : List ι) : ℂ := c (fmWordState N b w)

theorem fmWordState_append_singleton (N : ι → Module.End ℂ V) (b : ι → V)
    (w : List ι) (r : ι) :
    fmWordState N b (w ++ [r]) = wordProduct N w (b r) := by
  induction w with
  | nil => simp [fmWordState, wordProduct]
  | cons s w ih =>
    have hn : w ++ [r] ≠ [] := by simp
    simp [fmWordState, hn, ih, wordProduct, Module.End.mul_apply]

theorem fmWordSeries_append_singleton (N : ι → Module.End ℂ V) (b : ι → V)
    (c : V →ₗ[ℂ] ℂ) (w : List ι) (r : ι) :
    fmWordSeries N b c (w ++ [r]) = c (wordProduct N w (b r)) := by
  rw [fmWordSeries, fmWordState_append_singleton]

theorem fmWordSeries_derivative (N : ι → Module.End ℂ V) (b : ι → V)
    (c : V →ₗ[ℂ] ℂ) (r : ι) (w : List ι) :
    fmWordSeries N b c (r :: w) =
      c (b r) * wordSeriesUnit w + fmWordSeries N b (c.comp (N r)) w := by
  cases w <;> simp [fmWordSeries, fmWordState, wordSeriesUnit]

/-- Coefficients of the descriptor obtained by feedback. -/
def feedbackWordSeries (N : ι → Module.End ℂ V) (b : ι → V)
    (c : V →ₗ[ℂ] ℂ) (b₀ : V) (w : List ι) : ℂ :=
  -c (wordProduct (feedbackTuple N b c) w b₀)

/-- A telescoping identity for the feedback coefficients, with arbitrary output
functional. This proves inverse-series behavior directly from the operators. -/
theorem fmWordSeries_convolution_feedback (N : ι → Module.End ℂ V) (b : ι → V)
    (c d : V →ₗ[ℂ] ℂ) (b₀ : V) (hN : ∀ r, N r b₀ = 0) (w : List ι) :
    wordConvolution (fmWordSeries N b d) (feedbackWordSeries N b c b₀) w =
      d (wordProduct (feedbackTuple N b c) w b₀) - wordSeriesUnit w * d b₀ := by
  induction w generalizing d with
  | nil => simp [wordConvolution, fmWordSeries, fmWordState, wordProduct, wordSeriesUnit]
  | cons r w ih =>
    rw [wordConvolution]
    simp only [fmWordSeries, fmWordState, map_zero, zero_mul, zero_add]
    change wordConvolution (fun v => fmWordSeries N b d (r :: v))
      (feedbackWordSeries N b c b₀) w = _
    have hd : (fun v => fmWordSeries N b d (r :: v)) =
        (fun v => d (b r) * wordSeriesUnit v + fmWordSeries N b (d.comp (N r)) v) := by
      funext v
      exact fmWordSeries_derivative N b d r v
    rw [hd, wordConvolution_add_left, wordConvolution_smul_left,
      wordConvolution_unit_left, ih]
    simp only [LinearMap.comp_apply, hN r, map_zero, mul_zero, sub_zero,
      feedbackWordSeries, wordProduct, List.map_cons, List.prod_cons, Module.End.mul_apply,
      feedbackTuple, LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul,
      smul_eq_mul, wordSeriesUnit]
    ring

/-- The normalized polynomial series times the feedback descriptor series is
exactly the unit. -/
theorem feedbackWordSeries_inverse (N : ι → Module.End ℂ V) (b : ι → V)
    (c : V →ₗ[ℂ] ℂ) (b₀ : V) (hN : ∀ r, N r b₀ = 0) (hc : c b₀ = -1) :
    wordConvolution (fun w => wordSeriesUnit w + fmWordSeries N b c w)
      (feedbackWordSeries N b c b₀) = wordSeriesUnit := by
  funext w
  rw [wordConvolution_add_left, wordConvolution_unit_left,
    fmWordSeries_convolution_feedback N b c c b₀ hN]
  simp [feedbackWordSeries, hc]

/-- Symmetry of the original FM series therefore gives symmetry of the
constructed reciprocal descriptor. -/
theorem feedbackWordSeries_symmetric (N : ι → Module.End ℂ V) (b : ι → V)
    (c : V →ₗ[ℂ] ℂ) (b₀ : V) (hN : ∀ r, N r b₀ = 0) (hc : c b₀ = -1)
    (hs : wordSeriesAdjoint (fun w => wordSeriesUnit w + fmWordSeries N b c w) =
      (fun w => wordSeriesUnit w + fmWordSeries N b c w)) :
    wordSeriesAdjoint (feedbackWordSeries N b c b₀) = feedbackWordSeries N b c b₀ :=
  wordSeriesAdjoint_of_left_inverse _ _ hs (feedbackWordSeries_inverse N b c b₀ hN hc)

theorem polynomialMinimal_fmWordSeries {k : ℕ} (p : NCPolynomial k)
    (w : List (Fin k)) (hw : w ≠ []) :
    fmWordSeries (polynomialMinimalTuple p) (polynomialMinimalInput p)
      (polynomialMinimalOutput p) w = freeCoefficients p w := by
  cases w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton w r ih =>
    rw [fmWordSeries_append_singleton, polynomialMinimal_coefficient]

/-- Normalizing the scalar constant to one preserves the coefficient symmetry
of a self-adjoint polynomial. -/
theorem polynomial_normalized_series_symmetric {k : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) :
    wordSeriesAdjoint (fun w => wordSeriesUnit w +
      fmWordSeries (polynomialMinimalTuple p) (polynomialMinimalInput p)
        (polynomialMinimalOutput p) w) =
    (fun w => wordSeriesUnit w +
      fmWordSeries (polynomialMinimalTuple p) (polynomialMinimalInput p)
        (polynomialMinimalOutput p) w) := by
  funext w
  change star (wordSeriesUnit w.reverse +
    fmWordSeries (polynomialMinimalTuple p) (polynomialMinimalInput p)
      (polynomialMinimalOutput p) w.reverse) = _
  by_cases hw : w = []
  · subst w
    simp [wordSeriesUnit, fmWordSeries, fmWordState]
  · have hwr : w.reverse ≠ [] := by simpa using hw
    have hz (v : List (Fin k)) (hv : v ≠ []) : wordSeriesUnit v = 0 := by
      cases v <;> simp_all [wordSeriesUnit]
    rw [hz w hw, hz w.reverse hwr, polynomialMinimal_fmWordSeries p w hw,
      polynomialMinimal_fmWordSeries p w.reverse hwr]
    simpa using (hp.coefficient_reverse w).symm

def polynomialReciprocalTuple {k : ℕ} (p : NCPolynomial k) :
    Fin k → Module.End ℂ (PolynomialMinimalState p) :=
  feedbackTuple (polynomialMinimalTuple p) (polynomialMinimalInput p) (polynomialMinimalOutput p)

def polynomialReciprocalOutput {k : ℕ} (p : NCPolynomial k) :
    PolynomialMinimalState p →ₗ[ℂ] ℂ := -polynomialMinimalOutput p

/-- The reciprocal descriptor constructed from a nonconstant self-adjoint
polynomial is minimal and has conjugate-reversal symmetric word coefficients.
The normalized common-kernel input is constructed, not assumed. -/
theorem polynomial_reciprocal_descriptor_symmetric {k : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    ∃ b₀ : PolynomialMinimalState p,
      (∀ r, polynomialMinimalTuple p r b₀ = 0) ∧
      polynomialReciprocalOutput p b₀ = 1 ∧
      DescriptorReachable (polynomialReciprocalTuple p) b₀ ∧
      Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p) ∧
      (∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
        star (polynomialReciprocalOutput p
          (wordProduct (polynomialReciprocalTuple p) w.reverse b₀))) := by
  letI := polynomialMinimalState_nontrivial p hnc
  obtain ⟨v, hNv, hcv⟩ := exists_normalized_common_kernel (polynomialMinimalTuple p)
    (freeDegree p) (polynomialMinimalTuple_jointlyNilpotent p) (polynomialMinimalOutput p)
    (polynomialMinimalTuple_observable p)
  have hN₀ (r : Fin k) : polynomialMinimalTuple p r (-v) = 0 := by simp [hNv r]
  have hc₀ : polynomialMinimalOutput p (-v) = -1 := by simp [hcv]
  have hA₀ (r : Fin k) : polynomialReciprocalTuple p r (-v) = polynomialMinimalInput p r := by
    simp [polynomialReciprocalTuple, feedbackTuple, hNv r, hcv]
  have hr : DescriptorReachable (polynomialReciprocalTuple p) (-v) :=
    descriptorReachable_of_reachable _ (polynomialMinimalInput p) (-v) hA₀
      ((feedback_reachable_iff _ _ _).mpr (polynomialMinimalTuple_reachable p))
  have ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p) :=
    (observable_neg_iff _ _).mpr
      ((feedback_observable_iff _ _ _).mpr (polynomialMinimalTuple_observable p))
  refine ⟨-v, hN₀, ?_, hr, ho, ?_⟩
  · simp [polynomialReciprocalOutput, hc₀]
  · intro w
    have hs := feedbackWordSeries_symmetric (polynomialMinimalTuple p)
      (polynomialMinimalInput p) (polynomialMinimalOutput p) (-v) hN₀ hc₀
      (polynomial_normalized_series_symmetric p hp)
    have he := congrFun hs w
    simpa [wordSeriesAdjoint, feedbackWordSeries, polynomialReciprocalTuple,
      polynomialReciprocalOutput] using he.symm

/-- A genuine minimal self-adjoint descriptor: an invertible Hermitian metric,
Hermitian pencil coefficients, and the correct input/output pairing, all
constructed from the original self-adjoint free polynomial. -/
theorem exists_polynomial_minimal_hermitian_descriptor {k : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Basis κ ℂ (PolynomialMinimalState p)) :
    ∃ (b₀ : PolynomialMinimalState p) (H : Matrix κ κ ℂ),
      polynomialReciprocalOutput p b₀ = 1 ∧
      DescriptorReachable (polynomialReciprocalTuple p) b₀ ∧
      Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p) ∧
      H.conjTranspose = H ∧ H.det ≠ 0 ∧
      (∀ r, (H * LinearMap.toMatrix B B (polynomialReciprocalTuple p r)).conjTranspose =
        H * LinearMap.toMatrix B B (polynomialReciprocalTuple p r)) ∧
      (∀ j, ∑ i, star (B.repr b₀ i) * H i j = polynomialReciprocalOutput p (B j)) := by
  obtain ⟨b₀, hN, hb, hr, ho, hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  refine ⟨b₀, descriptorHankelMatrix _ _ _ hr B, hb, hr, ho,
    descriptorHankelMatrix_hermitian _ _ _ hr hs B,
    descriptorHankelMatrix_det_ne_zero _ _ _ hr ho hs B,
    descriptorHankelMatrix_coefficient_hermitian _ _ _ hr hs B, ?_⟩
  intro j
  change (∑ i, star (B.repr b₀ i) *
    descriptorHankelForm _ _ _ hr (B i) (B j)) = _
  rw [← descriptorHankelForm_basis_left _ _ _ hr hs B,
    descriptorHankelForm_input _ _ _ hr hs]

/-- The polynomial coefficient series with scalar constant normalized to one. -/
def polynomialNormalizedCoefficients {k : ℕ} (p : NCPolynomial k) (w : List (Fin k)) : ℂ :=
  if w = [] then 1 else freeCoefficients p w

theorem polynomialNormalizedCoefficients_eq {k : ℕ} (p : NCPolynomial k) :
    polynomialNormalizedCoefficients p = (fun w => wordSeriesUnit w +
      fmWordSeries (polynomialMinimalTuple p) (polynomialMinimalInput p)
        (polynomialMinimalOutput p) w) := by
  funext w
  by_cases hw : w = []
  · subst w
    simp [polynomialNormalizedCoefficients, wordSeriesUnit, fmWordSeries, fmWordState]
  · rw [polynomialNormalizedCoefficients, if_neg hw, polynomialMinimal_fmWordSeries p w hw]
    have hz : wordSeriesUnit w = 0 := by cases w <;> simp_all [wordSeriesUnit]
    rw [hz, zero_add]

/-- Explicit identification with the inverse of the original polynomial's
constant-one-normalized coefficient series. -/
theorem polynomial_reciprocal_inverse {k : ℕ} (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p)
    (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1) :
    wordConvolution (polynomialNormalizedCoefficients p)
      (fun w => polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)) =
      wordSeriesUnit := by
  have hc : polynomialMinimalOutput p b₀ = -1 := by
    change -polynomialMinimalOutput p b₀ = 1 at hb
    exact neg_eq_iff_eq_neg.mp hb
  rw [polynomialNormalizedCoefficients_eq]
  exact feedbackWordSeries_inverse (polynomialMinimalTuple p) (polynomialMinimalInput p)
    (polynomialMinimalOutput p) b₀ hN hc

/-- Reachability and observability of a single-input descriptor imply genuine
minimum state dimension among all realizations of its word coefficients. -/
theorem descriptor_reachable_observable_minimum_dimension
    [Nonempty ι] [FiniteDimensional ℂ V]
    {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (B : ι → Module.End ℂ U) (d : U) (e : U →ₗ[ℂ] ℂ)
    (hr : DescriptorReachable A b) (ho : Observable A c)
    (he : ∀ w, c (wordProduct A w b) = e (wordProduct B w d)) :
    Module.finrank ℂ V ≤ Module.finrank ℂ U := by
  classical
  have hreach : Reachable A (fun _ => b) := by
    intro W hW hb
    exact hr W hW (hb (Classical.choice inferInstance))
  exact reachable_observable_minimum_dimension A (fun _ => b) c B (fun _ => d) e
    hreach ho (fun w _ => he w)

/-- The constructed reciprocal descriptor has the least possible state
dimension, not only the invariant-subspace minimality properties. -/
theorem polynomial_reciprocal_minimum_dimension {k : ℕ} (p : NCPolynomial k)
    (hnc : Nonconstant p) (b₀ : PolynomialMinimalState p)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (B : Fin k → Module.End ℂ U) (d : U) (e : U →ₗ[ℂ] ℂ)
    (he : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      e (wordProduct B w d)) :
    Module.finrank ℂ (PolynomialMinimalState p) ≤ Module.finrank ℂ U := by
  obtain ⟨w, r, hw⟩ := exists_nonzero_polynomialFM_coefficient p hnc
  letI : Nonempty (Fin k) := ⟨r⟩
  exact descriptor_reachable_observable_minimum_dimension _ _ _ B d e hr ho he

end PolynomialWigner
