import PolynomialWigner_Paper.StarTrace

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable (W : WignerInput k β Ω μ) [IsProbabilityMeasure μ]

def StarMean (W : WignerInput k β Ω μ) (P : Pencil k d) (E : ℝ) (N : ℕ)
    (A : InternalMatrix d) (u : ℝ) : Prop :=
  ∀ s t, ‖∫ ω, pairValue W P N (starArg E N s) (starArg E N t) A Aᴴ ω ∂μ‖ ≤ u

omit [IsProbabilityMeasure μ] in
theorem rescaleStar {c u : ℝ} (hc : 0 < c) (A : InternalMatrix d)
    (h : StarMean W P E N ((c:ℂ)⁻¹ • A) u) : StarMean W P E N A (c^2*u) := by
  intro s t
  have h1 := h s t
  rw [conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal] at h1
  simp_rw [pairValueScale] at h1
  rw [integral_const_mul,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hc,inv_pow,inv_mul_le_iff₀ (by positivity)] at h1
  exact h1

theorem starEstimate {b : BoundaryData d} (hr : PaperRegular D E b)
    (H : TwoPoint D E r h K) (hm : MeanLaw W D E r h)
    {c ξ : ℝ} (hc : 0 < c) (hx : 0 < ξ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ N in atTop, ∀ A : InternalMatrix d,
      ‖A‖ ≤ c → trace (b.P*A) = 0 → StarMean W P E N A (L*(N:ℝ)^ξ) := by
  obtain ⟨M,hM,hm'⟩ := hm (2/5) ξ (by norm_num) (by norm_num) hx
  have hk := H.positive
  have hd := dimC_pos (d:=d)
  have he := dysonBoundaryValue_eq_of_tendsto D E hr.1.2.2
  refine ⟨c^2*(M*3 + dimC d*K),by positivity,?_⟩
  filter_upwards [hm',starSmall H.valid.2.1,eventually_gt_atTop 0] with N h0 h1 hn
  intro A ha ht
  rw [mul_assoc (c^2)]
  apply rescaleStar W hc
  let B := (c:ℂ)⁻¹ • A
  have hb : ‖B‖ ≤ 1 := by
    unfold B
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hc,inv_mul_le_iff₀ hc,mul_one]
    exact ha
  have ht' : trace (b.P*B) = 0 := by
    unfold B
    rw [Matrix.mul_smul,trace_smul,ht,smul_zero]
  intro s t
  have a := starPair (E:=E) H.valid.1 hn h1 s t
  have hB : Test D (starArg E N s).re B := by
    rw [starRe,Test,he,imagPlus]
    exact ⟨hb,ht'⟩
  have hB' : Test D (starArg E N s).re Bᴴ := by
    rw [starRe,Test,he,imagPlus,Matrix.l2_opNorm_conjTranspose]
    exact ⟨hb,trace_regular_adjoint _ _ b.hermitianP ht'⟩
  have h2 := pairValueMean W H a hB hB' (fun T hT => (h0 _ _ a B Bᴴ T hB hB' hT).symm)
  rw [height,starIm E hn,starIm E hn,min_self] at h2
  have hn' : 1 ≤ (N:ℝ)^ξ := Real.one_le_rpow (by exact_mod_cast hn) hx.le
  apply h2.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (starRates hn) (by positivity))
    (le_mul_of_one_le_right (by positivity : 0 ≤ dimC d*K) hn')).trans_eq
  ring

#print axioms starEstimate
end PolynomialWigner.Paper45
