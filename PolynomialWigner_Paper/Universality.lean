import PolynomialWigner_Paper.Characterization
import PolynomialWigner_Paper.AlgebraicInputs

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace PolynomialWigner.Paper45
universe u
variable {k : ℕ} {p : NCPolynomial k} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {β : Beta} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000

/-- Proposition 6.3 for the given Schur pencil. No condition of minimality,
real coefficients of the pencil, or noncompositeness is needed here. -/
theorem regularEnergy (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (hreal : β = .one → RealCoefficients p)
    (E y : ℝ) (hy : BulkAt p hp E y) (b : BoundaryData (Fintype.card κ))
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b) :
    VagueLawConverges μ
      (canonicalScaledProcess (canonicalSpectralRealization W p hp) E y).configuration
      (BourgadeHuang.RationalBulk.sineBetaLaw (betaRational β) (betaRational_pos β) :
        Measure LocalCountingMeasure) := by
  have hρ : fockSpectralDensity p hp E = y / Real.pi :=
    congrArg (fun t : ℝ => t / Real.pi) hy.2.limUnder_eq
  have he : b.sigma = y := by
    rw [S.sigma_eq_fockSpectralDensity hp E b hr.1, hρ, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [← he]
  let L := canonicalSpectralRealization W p hp
  let R := canonicalScaledProcess L E b.sigma
  let X := scaledAnchoredState L E b.sigma b.center R
  have h := loopRate S hp W E hr L hreal
  have hv := vanishing_of_rate L E b.sigma b.center R h
  exact characterization (betaRational β) (betaRational_pos β) μ X
    (measurable_scaledAnchoredState L E b.sigma b.center R)
    (fun N q => integrable_microscopicResolvent_norm_pow
      (measurable_scaledParticles L E b.sigma N) b.center (w:=Complex.I) (by simp) q)
    ((imported_vanishingHierarchy_iff μ β X).mpr hv)

/-- Theorem 1.4. The exceptional set is chosen before the symmetry class,
energy, probability space and Wigner family. The positive boundary limit y
is π times the free density. -/
theorem bulk (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hnc : Noncomposite p) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ β : Beta, (β = .one → RealCoefficients p) →
      ∀ E ∉ T, ∀ y, BulkAt p hp E y →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k β Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp) E y).configuration
          (BourgadeHuang.RationalBulk.sineBetaLaw (betaRational β) (betaRational_pos β) :
            Measure LocalCountingMeasure) := by
  obtain ⟨L,hm,_⟩ := minimalExists p hp
  obtain ⟨T,hT,h⟩ := genericRS p hp hnc L hm
  refine ⟨T,hT,?_⟩
  intro β hreal E he y hy Ω _ μ _ W
  obtain ⟨b,hr,hp'⟩ := h E he y hy
  exact regularEnergy L.S hp W hreal E y hy b ⟨hr,hp'⟩

#print axioms regularEnergy
#print axioms bulk
end PolynomialWigner.Paper45
