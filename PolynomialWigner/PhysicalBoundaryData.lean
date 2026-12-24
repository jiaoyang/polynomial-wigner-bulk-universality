import PolynomialWigner.DysonIFT
import PolynomialWigner.FockPositivity

/-! Actual Hermitian boundary data from a positive physical Dyson branch.
The scalar boundary density is real analytic and its normalization agrees with
Definition 2.3. No boundary matrix or positivity is postulated. -/
noncomputable section
open scoped Topology BigOperators ComplexOrder Matrix
open Filter Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 800000
variable {k d : ℕ}

/-- Hermitian real part, paired with the previously defined imaginary part. -/
def hermitianReal {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 : ℂ)⁻¹ • (A + A.conjTranspose)

theorem hermitianReal_hermitian {ι : Type*} (A : Matrix ι ι ℂ) :
    (hermitianReal A).conjTranspose = hermitianReal A := by
  simp [hermitianReal, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

theorem hermitianImag_hermitian {ι : Type*} (A : Matrix ι ι ℂ) :
    (hermitianImag A).conjTranspose = hermitianImag A := by
  apply Matrix.ext
  intro i j
  simp [hermitianImag, Matrix.conjTranspose_apply, Complex.ext_iff]
  ring_nf
  simp

theorem hermitianReal_add_I_imag {ι : Type*} (A : Matrix ι ι ℂ) :
    hermitianReal A + Complex.I • hermitianImag A = A := by
  apply Matrix.ext
  intro i j
  simp [hermitianReal, hermitianImag, Matrix.conjTranspose_apply, Complex.ext_iff]
  ring_nf
  simp

@[simp] theorem hermitianImag_diagonal_re {ι : Type*} (A : Matrix ι ι ℂ) (i : ι) :
    (hermitianImag A i i).re = (A i i).im := by
  simp [hermitianImag, Matrix.conjTranspose_apply]
  ring

theorem continuous_hermitianImag : Continuous (hermitianImag : InternalMatrix d → InternalMatrix d) := by
  unfold hermitianImag
  fun_prop

/-- Positive semidefiniteness is preserved by entrywise matrix limits. -/
theorem posSemidef_of_tendsto {α : Type*} {l : Filter α} [NeBot l]
    {A : α → InternalMatrix d} {B : InternalMatrix d}
    (hlim : Tendsto A l (𝓝 B)) (hpos : ∀ᶠ x in l, (A x).PosSemidef) :
    B.PosSemidef := by
  constructor
  · have hstar : Tendsto (fun x => (A x).conjTranspose) l (𝓝 B.conjTranspose) :=
      (continuous_id.matrix_conjTranspose.tendsto B).comp hlim
    apply tendsto_nhds_unique hstar
    exact hlim.congr' (hpos.mono fun x hx => hx.1.eq.symm)
  · intro v
    have hc : Continuous (fun M : InternalMatrix d => dotProduct (star v) (M *ᵥ v)) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact ge_of_tendsto (hc.tendsto B |>.comp hlim) (hpos.mono fun x hx => hx.2 v)

/-- The actual upper boundary limit of a Herglotz matrix has positive imaginary part. -/
theorem boundary_imaginary_posSemidef {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (hpos : ∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef)
    {B : InternalMatrix d}
    (hlim : Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 B)) : (hermitianImag B).PosSemidef := by
  apply posSemidef_of_tendsto (continuous_hermitianImag.tendsto B |>.comp hlim)
  filter_upwards [eventually_mem_nhdsWithin] with η hη
  exact hpos _ (by simpa using hη)

/-- Construct the article's boundary data from its actual upper limit. -/
def boundaryDataOfMatrix (B : InternalMatrix d) (hpos : (hermitianImag B).PosSemidef)
    (hbulk : 0 < (B 0 0).im) : BoundaryData d where
  U := hermitianReal B
  P := hermitianImag B
  hermitianU := hermitianReal_hermitian B
  hermitianP := hermitianImag_hermitian B
  positiveP := hpos
  sigma_pos := by simpa using hbulk

@[simp] theorem boundaryDataOfMatrix_plus (B : InternalMatrix d) hpos hbulk :
    (boundaryDataOfMatrix B hpos hbulk).plus = B := hermitianReal_add_I_imag B

@[simp] theorem boundaryDataOfMatrix_sigma (B : InternalMatrix d) hpos hbulk :
    (boundaryDataOfMatrix B hpos hbulk).sigma = (B 0 0).im :=
  hermitianImag_diagonal_re B 0

/-- The imaginary scalar boundary of a holomorphic matrix branch is real analytic. -/
theorem analyticAt_boundary_density {F : ℂ → InternalMatrix d} {E : ℝ}
    (hF : AnalyticAt ℂ F E) :
    AnalyticAt ℝ (fun x : ℝ => (F x 0 0).im / Real.pi) E := by
  have hentry : AnalyticAt ℂ (fun z => F z 0 0) E :=
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF 0)) 0
  have hre : AnalyticAt ℝ (fun x : ℝ => F x 0 0) E :=
    (hentry.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt E)
  simpa only [Function.comp_apply, Complex.imCLM_apply, div_eq_mul_inv] using
    ((Complex.imCLM.analyticAt _).comp hre).mul (analyticAt_const (v := Real.pi⁻¹))

/-- At each regular energy the actual physical branch supplies an analytic scalar
density candidate. At its positive points it supplies all boundary data and the
article's normalization `σ = π ρ`. -/
theorem conditionR_physical_boundary_data {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D)
    (hpos : ∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef) :
    ∃ F : ℂ → InternalMatrix d, AnalyticAt ℂ F E ∧
      (∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → D.M z = F z) ∧
      AnalyticAt ℝ (fun x : ℝ => (F x 0 0).im / Real.pi) E ∧
      (hermitianImag (F E)).PosSemidef ∧
      (0 < (F E 0 0).im / Real.pi → ∃ b : BoundaryData d,
        b.plus = F E ∧ b.sigma = Real.pi * ((F E 0 0).im / Real.pi) ∧
        Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 b.plus)) := by
  obtain ⟨F, hF, hagree, _, _⟩ := conditionR_upper_analytic_continuation D E hR hHol
  have hlim := upper_limit_of_continuous_germ D E F hF.continuousAt hagree
  have hP := boundary_imaginary_posSemidef D E hpos hlim
  refine ⟨F, hF, hagree, analyticAt_boundary_density hF, hP, ?_⟩
  intro hρ
  have hbulk : 0 < (F E 0 0).im := (div_pos_iff_of_pos_right Real.pi_pos).mp hρ
  refine ⟨boundaryDataOfMatrix (F E) hP hbulk, boundaryDataOfMatrix_plus .., ?_, ?_⟩
  · rw [boundaryDataOfMatrix_sigma]
    field_simp
  · simpa using hlim

/-- The actual upper limit, using the canonical topological limit operator.  At
regular energies its existence and uniqueness are proved below. -/
def dysonBoundaryValue {L : Pencil k d} (D : DysonData L) (E : ℝ) : InternalMatrix d :=
  limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))

/-- Boundary density in the Stieltjes-transform normalization. -/
def dysonBoundaryDensity {L : Pencil k d} (D : DysonData L) (E : ℝ) : ℝ :=
  (dysonBoundaryValue D E 0 0).im / Real.pi

theorem dysonBoundaryValue_eq_of_tendsto {L : Pencil k d} (D : DysonData L) (E : ℝ)
    {B : InternalMatrix d}
    (hlim : Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 B)) : dysonBoundaryValue D E = B := hlim.limUnder_eq

theorem conditionR_tendsto_boundaryValue {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (dysonBoundaryValue D E)) := by
  obtain ⟨B, hB⟩ := conditionR_boundary_limit D E hR hHol
  rwa [dysonBoundaryValue_eq_of_tendsto D E hB]

/-- Any local continuous upper extension identifies all nearby boundary values;
this glues independently constructed analytic germs by uniqueness of limits. -/
theorem dysonBoundaryValue_eventually_eq {L : Pencil k d} (D : DysonData L)
    {E : ℝ} {F : ℂ → InternalMatrix d} (hF : AnalyticAt ℂ F E)
    (hagree : ∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → D.M z = F z) :
    ∀ᶠ x : ℝ in 𝓝 E, dysonBoundaryValue D x = F x := by
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 E) (𝓝 (E : ℂ)) :=
    Complex.continuous_ofReal.tendsto E
  filter_upwards [hc.eventually hF.eventually_continuousAt,
    hc.eventually hagree.eventually_nhds] with x hx hxa
  exact dysonBoundaryValue_eq_of_tendsto D x
    (upper_limit_of_continuous_germ D x F hx hxa)

/-- The globally defined physical boundary density is real analytic at every
regular energy. -/
theorem conditionR_analyticAt_boundaryDensity {L : Pencil k d} (D : DysonData L)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    AnalyticAt ℝ (dysonBoundaryDensity D) E := by
  obtain ⟨F, hF, hagree, _, _⟩ := conditionR_upper_analytic_continuation D E hR hHol
  apply (analyticAt_boundary_density hF).congr
  filter_upwards [dysonBoundaryValue_eventually_eq D hF hagree] with x hx
  simp only [dysonBoundaryDensity, hx]

theorem conditionR_boundaryValue_posSemidef {L : Pencil k d} (D : DysonData L)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D)
    (hpos : ∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef) :
    (hermitianImag (dysonBoundaryValue D E)).PosSemidef :=
  boundary_imaginary_posSemidef D E hpos (conditionR_tendsto_boundaryValue D E hR hHol)

theorem conditionR_boundaryDensity_nonneg {L : Pencil k d} (D : DysonData L)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D)
    (hpos : ∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef) :
    0 ≤ dysonBoundaryDensity D E := by
  have hp := conditionR_boundaryValue_posSemidef D E hR hHol hpos
  have hdiag : 0 ≤ hermitianImag (dysonBoundaryValue D E) 0 0 := by
    simpa only [← Pi.single_star, star_one, Matrix.mulVec_single_one,
      single_dotProduct, one_mul, Matrix.transpose_apply] using hp.2 (Pi.single 0 1)
  apply div_nonneg _ Real.pi_pos.le
  have hh := (Complex.nonneg_iff.mp hdiag).1
  simpa using hh

/-- A harmless total value used only outside positive regular bulk energies. -/
def defaultBoundaryData (d : ℕ) : BoundaryData d where
  U := 0
  P := 1
  hermitianU := Matrix.conjTranspose_zero
  hermitianP := Matrix.conjTranspose_one
  positiveP := Matrix.PosSemidef.one
  sigma_pos := by simp

/-- Total boundary-data function; on the positive regular bulk this is the actual
physical upper limit, as proved in `conditionR_physicalBoundaryData`. -/
def physicalBoundaryData {L : Pencil k d} (D : DysonData L) (E : ℝ) : BoundaryData d := by
  classical
  exact if h : (hermitianImag (dysonBoundaryValue D E)).PosSemidef ∧
      0 < (dysonBoundaryValue D E 0 0).im then
    boundaryDataOfMatrix (dysonBoundaryValue D E) h.1 h.2
  else defaultBoundaryData d

/-- The canonical physical boundary data has the correct upper limit and the
exact article normalization at every positive regular density point. -/
theorem conditionR_physicalBoundaryData {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D)
    (hpos : ∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef)
    (hρ : 0 < dysonBoundaryDensity D E) :
    (physicalBoundaryData D E).plus = dysonBoundaryValue D E ∧
    (physicalBoundaryData D E).sigma = Real.pi * dysonBoundaryDensity D E ∧
    Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (physicalBoundaryData D E).plus) := by
  have hp := conditionR_boundaryValue_posSemidef D E hR hHol hpos
  have hb : 0 < (dysonBoundaryValue D E 0 0).im :=
    (div_pos_iff_of_pos_right Real.pi_pos).mp hρ
  have he : (physicalBoundaryData D E).plus = dysonBoundaryValue D E := by
    simp [physicalBoundaryData, hp, hb]
  refine ⟨he, ?_, ?_⟩
  · simp [physicalBoundaryData, hp, hb, dysonBoundaryDensity]
    field_simp
  · rw [he]
    exact conditionR_tendsto_boundaryValue D E hR hHol

end PolynomialWigner
