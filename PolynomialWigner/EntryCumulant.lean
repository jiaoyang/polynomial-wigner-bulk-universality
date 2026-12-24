import PolynomialWigner.Cumulant
import PolynomialWigner.EntryCovariance

/-!
# Joint entry-cumulant bounds from the actual Wigner assumptions

Only the norm moments of one complex entry are used. Real and imaginary
coordinates may be arbitrarily dependent. The resulting constant is uniform
in the matrix size, input label, entry position, and coordinate choices.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- Either scalar coordinate of an entry is bounded by its complex norm. -/
theorem norm_entryCoordinate_le (c : Bool) (z : ℂ) :
    ‖(entryCoordinate c z : ℂ)‖ ≤ ‖z‖ := by
  cases c
  · simpa [entryCoordinate] using Complex.abs_re_le_norm z
  · simpa [entryCoordinate] using Complex.abs_im_le_norm z

section CoordinateProducts
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem norm_coordinate_product_le (s : Finset ι) (c : ι → Bool) (z : ℂ) :
    ‖∏ i ∈ s, (entryCoordinate (c i) z : ℂ)‖ ≤ ‖z‖ ^ s.card := by
  rw [norm_prod]
  calc
    ∏ i ∈ s, ‖(entryCoordinate (c i) z : ℂ)‖ ≤ ∏ _i ∈ s, ‖z‖ :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_entryCoordinate_le (c i) z)
    _ = _ := by simp

theorem norm_distinguished_coordinate_product_le (s : Finset ι) (c₀ : Bool)
    (c : ι → Bool) (z : ℂ) :
    ‖(entryCoordinate c₀ z : ℂ) * ∏ i ∈ s, (entryCoordinate (c i) z : ℂ)‖ ≤
      ‖z‖ ^ (s.card + 1) := by
  rw [norm_mul, pow_succ, mul_comm (‖z‖ ^ s.card)]
  exact mul_le_mul (norm_entryCoordinate_le c₀ z) (norm_coordinate_product_le s c z)
    (norm_nonneg _) (norm_nonneg _)
end CoordinateProducts

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- A fixed nonnegative choice of the moment constants in Assumption 1.1. -/
def entryMomentConstant (q : ℕ) : ℝ := max (Classical.choose (W.uniform_moments q)) 0

theorem entryMomentConstant_nonneg (q : ℕ) : 0 ≤ W.entryMomentConstant q := le_max_right _ _

/-- Rescaled moments from the model assumptions, with constants uniform in `N`. -/
theorem scaled_entry_moment_le (q N : ℕ) (hN : 0 < N) (r : Fin k) (i j : Fin N) :
    (∫ ω, ‖W.X N r ω i j‖ ^ q ∂μ) ≤
      (Real.sqrt N)⁻¹ ^ q * W.entryMomentConstant q := by
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hb := (Classical.choose_spec (W.uniform_moments q)) N hN r i j
  have hb' : (∫ ω, (Real.sqrt N * ‖W.X N r ω i j‖) ^ q ∂μ) ≤
      W.entryMomentConstant q := hb.trans (le_max_left _ _)
  simp_rw [mul_pow] at hb'
  rw [integral_const_mul] at hb'
  have hd : (∫ ω, ‖W.X N r ω i j‖ ^ q ∂μ) ≤
      W.entryMomentConstant q / (Real.sqrt N) ^ q :=
    (le_div_iff₀ (pow_pos hs q)).mpr (by simpa [mul_comm] using hb')
  simpa [div_eq_mul_inv, inv_pow, mul_comm] using hd

/-- Every labeled coordinate product of one entry is integrable. -/
theorem coordinate_product_integrable {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → Bool) (N : ℕ) (r : Fin k) (i j : Fin N) :
    Integrable (fun ω => ∏ a ∈ s, (entryCoordinate (c a) (W.X N r ω i j) : ℂ)) μ := by
  apply (W.moment_integrable N r i j s.card).mono'
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro a ha
    exact Complex.measurable_ofReal.comp ((measurable_entryCoordinate (c a)).comp
      (W.measurable_entry N r i j))
  · exact Filter.Eventually.of_forall (fun ω => norm_coordinate_product_le s c _)

/-- The joint product moment of any labeled coordinate list has the expected
power of the entry scale. -/
theorem coordinate_blockMoment_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → Bool) (N : ℕ) (hN : 0 < N) (r : Fin k) (i j : Fin N) :
    ‖blockMoment μ (fun a ω => (entryCoordinate (c a) (W.X N r ω i j) : ℂ)) s‖ ≤
      (Real.sqrt N)⁻¹ ^ s.card * W.entryMomentConstant s.card := by
  apply (norm_integral_le_of_norm_le (W.moment_integrable N r i j s.card)
    (Filter.Eventually.of_forall (fun ω => norm_coordinate_product_le s c _))).trans
  exact W.scaled_entry_moment_le s.card N hN r i j

/-- The distinguished moment has one further factor of `N⁻¹ᐟ²`. -/
theorem coordinate_distinguishedBlockMoment_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c₀ : Bool) (c : ι → Bool) (N : ℕ) (hN : 0 < N)
    (r : Fin k) (i j : Fin N) :
    ‖distinguishedBlockMoment μ (fun ω => (entryCoordinate c₀ (W.X N r ω i j) : ℂ))
      (fun a ω => (entryCoordinate (c a) (W.X N r ω i j) : ℂ)) s‖ ≤
      (Real.sqrt N)⁻¹ ^ (s.card + 1) * W.entryMomentConstant (s.card + 1) := by
  apply (norm_integral_le_of_norm_le (W.moment_integrable N r i j (s.card + 1))
    (Filter.Eventually.of_forall (fun ω =>
      norm_distinguished_coordinate_product_le s c₀ c _))).trans
  exact W.scaled_entry_moment_le (s.card + 1) N hN r i j

/-- The all-orders joint-cumulant estimate in Lemma 3.8, derived directly from
`WignerInput.uniform_moments`. Its constant is independent of the entry, the
dimension, and all choices of real or imaginary coordinates. -/
theorem coordinate_cumulant_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c₀ : Bool) (c : ι → Bool) (N : ℕ) (hN : 0 < N)
    (r : Fin k) (i j : Fin N) :
    ‖entryBlockCumulant μ (fun ω => (entryCoordinate c₀ (W.X N r ω i j) : ℂ))
      (fun a ω => (entryCoordinate (c a) (W.X N r ω i j) : ℂ)) s‖ ≤
      (Real.sqrt N)⁻¹ ^ (s.card + 1) *
        jointCumulantMajorant (fun t : Finset ι => W.entryMomentConstant t.card)
          (fun t : Finset ι => W.entryMomentConstant (t.card + 1)) s := by
  exact norm_jointCumulant_le_scaled _ _ _ _ _
    (fun t => W.coordinate_blockMoment_le t c N hN r i j)
    (fun t => W.coordinate_distinguishedBlockMoment_le t c₀ c N hN r i j) s

end WignerInput
end PolynomialWigner
