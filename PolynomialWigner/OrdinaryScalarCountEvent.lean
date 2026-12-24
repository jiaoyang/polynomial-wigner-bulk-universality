import PolynomialWigner.OrdinaryMicroscopicDecomposition

/-! The scalar count event is a consequence of the original averaged
ordinary local law and the genuine regular Dyson boundary germ. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section Pencil
variable (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))

include hnil ho in
/-- The scalar particle transform is exactly the distinguished entry of the
actual physical mean of the same minimal pencil. -/
theorem polynomialMinimalPencil_mean_first_entry
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) :
    physicalBlockMeanLinearMap (N:ℂ)⁻¹
      (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹) 0 0 =
      physicalStieltjes (polynomialMatrixEigenvalues p hp X hX) z := by
  rw [polynomialMinimalPencil_mean_spectral p hp b₀ hnil hb hr ho hs B X hX z hz]
  exact matrixSpectralTransform_first_entry _ _ _ 0
    (minimalSchurBackground_mean_first_entry p b₀ hb hr B X)
    (minimalOverlapEigenvectors_weight_first_entry p hp b₀ hb hr B X hX) z

include hnil ho in
/-- The genuine ordinary averaged error bounds the scalar imaginary part. -/
theorem polynomialMinimalPencil_scalar_im_le
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) (M : InternalMatrix (Fintype.card κ)) (A C : ℝ)
    (herror : ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
      (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹)-M‖≤A)
    (hM : ‖M‖≤C) :
    (physicalStieltjes (polynomialMatrixEigenvalues p hp X hX) z).im≤A+C := by
  rw [←polynomialMinimalPencil_mean_first_entry p hp b₀ hnil hb hr ho hs B X hX z hz]
  apply (Complex.im_le_norm _).trans
  apply (Matrix.norm_entry_le_entrywise_sup_norm _).trans
  calc
    _ ≤ ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
      (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹)-M‖+‖M‖ :=
        by simpa only [add_comm] using norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := add_le_add herror hM
end Pencil

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : WignerInput k β Ω μ)
variable (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (D : DysonData (polynomialMinimalPencil p hp b₀ hb hr hs B))
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hR : RegularAt D E b) (hHol : UpperHolomorphic D)

include hnil ho hR hHol in
/-- The scalar event required by the count/hierarchy construction is derived
from the original uniform averaged local law. Its loss is chosen as δ/2. -/
theorem ordinary_scalar_count_event_of_averaged
    (a₀ : ℝ) (ha₀ : 0<a₀) (G : ℝ → ℝ → ℕ → Set Ω)
    (hG : ∀δ,0<δ → δ<1 → ∀ρ,0<ρ → ∀q : ℝ,0<q → ∀ᶠ N in atTop,
      μ (G δ ρ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-q)))
    (hmean : ∀δ,0<δ → δ<1 → ∀ρ,0<ρ → ∀ᶠ N in atTop,∀ω∈G δ ρ N,∀η,
      (N:ℝ)^(δ-1)≤η → η≤a₀ →
      ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
          ((E:ℂ)+(η:ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)-D.M ((E:ℂ)+(η:ℂ)*Complex.I)‖≤
        (N:ℝ)^ρ/((N:ℝ)*η)) :
    ∃a M : ℝ,0<a ∧ 0≤M ∧ ∃H : ℝ → ℕ → Set Ω,
      (∀δ,0<δ → δ<1 → ∀q : ℝ,0<q → ∀ᶠ N in atTop,
        μ (H δ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-q))) ∧
      (∀δ,0<δ → δ<1 → ∀ᶠ N in atTop,∀ω∈H δ N,∀η,
        (N:ℝ)^(δ-1)≤η → η≤a →
          (physicalStieltjes (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
            (fun r=>W.hermitian N r ω)) ((E:ℂ)+(η:ℂ)*Complex.I)).im≤M) := by
  obtain ⟨r,C,hrpos,hC,hboundary⟩ := regular_boundary_matrix_linear_bound D E b hR hHol
  let a := min a₀ (r/2)
  have ha : 0<a := lt_min ha₀ (half_pos hrpos)
  have haa₀ : a≤a₀ := min_le_left _ _
  have har : a<r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let M := 1+‖b.plus‖+C*a
  have hM : 0≤M := by dsimp [M]; positivity
  refine ⟨a,M,ha,hM,(fun δ=>G δ (δ/2)),?_,?_⟩
  · intro δ hδ hδ1 q hq
    exact hG δ hδ hδ1 (δ/2) (half_pos hδ) q hq
  · intro δ hδ hδ1
    filter_upwards [hmean δ hδ hδ1 (δ/2) (half_pos hδ),eventually_ge_atTop 1]
      with N hmeanN hN
    intro ω hω η hη hηa
    have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
    have hn : 0<(N:ℝ) := zero_lt_one.trans_le hn1
    have hηpos : 0<η := (Real.rpow_pos_of_pos hn _).trans_le hη
    have hz : (((E:ℂ)+(η:ℂ)*Complex.I):ℂ).im≠0 := by simpa using hηpos.ne'
    have hηnorm : ‖((E:ℂ)+(η:ℂ)*Complex.I)-(E:ℂ)‖=η := by
      simp [norm_mul,abs_of_pos hηpos]
    have hDM : ‖D.M ((E:ℂ)+(η:ℂ)*Complex.I)‖≤‖b.plus‖+C*a := by
      have hbnd := hboundary ((E:ℂ)+(η:ℂ)*Complex.I)
        (by rw [hηnorm]; exact hηa.trans_lt har) (by simpa using hηpos)
      rw [hηnorm] at hbnd
      calc
        _ ≤ ‖D.M ((E:ℂ)+(η:ℂ)*Complex.I)-b.plus‖+‖b.plus‖ := by simpa only [add_comm] using norm_le_norm_add_norm_sub' _ _
        _ ≤ C*η+‖b.plus‖ := add_le_add_right hbnd _
        _ ≤ _ := by nlinarith
    have hNt : (N:ℝ)*(N:ℝ)^(δ-1)=(N:ℝ)^δ := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hn]
      congr 1
      ring
    have hsmall : (N:ℝ)^(δ/2)/((N:ℝ)*η)≤1 := by
      apply (div_le_one₀ (mul_pos hn hηpos)).mpr
      calc
        _ ≤ (N:ℝ)^δ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (N:ℝ)*(N:ℝ)^(δ-1) := hNt.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hη hn.le
    have hres := polynomialMinimalPencil_scalar_im_le p hp b₀ hnil hb hr ho hs B
      (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω) ((E:ℂ)+(η:ℂ)*Complex.I) hz
      (D.M ((E:ℂ)+(η:ℂ)*Complex.I)) 1 (‖b.plus‖+C*a)
      ((hmeanN ω hω η hη (hηa.trans haa₀)).trans hsmall) hDM
    exact hres.trans_eq (by dsimp [M]; ring)

end WignerInput
end PolynomialWigner
