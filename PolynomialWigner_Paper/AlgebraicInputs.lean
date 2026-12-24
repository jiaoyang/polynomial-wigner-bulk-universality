import PolynomialWigner_Paper.Path
import PolynomialWigner_Paper.FeedbackDet
import PolynomialWigner_Paper.Existence

/-! The generic determinant theorem, Proposition 3.12, and Proposition 3.3.
The assembly at the bottom still requires the microscopic loop estimate. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Incidence MeasureTheory
open scoped ComplexOrder
universe u
variable {k : ℕ}

theorem pencilFactorProperty (k : ℕ) : PencilFactorProperty k := by
  intro d hd A hi _
  refine ⟨d*d+2,?_⟩
  intro n hn a b hab
  have hs : d*d+1 < n := hn
  by_contra! h
  obtain ⟨P,hP⟩ := pointOnFactor A hi hs b a h.2 (hab.trans (mul_comm _ _))
  obtain ⟨Q,hQ⟩ := pointOnFactor A hi hs a b h.1 hab
  exact (pathDichotomy hd a b hab P Q).elim hP hQ

/-- Theorem 3.11(b) for every normalized free atom, without a star assumption. -/
theorem genericAtoms (f : NCPolynomial k) (hf : Irreducible f) (h₁ : constantTerm f = 1) :
    ∃ N : ℕ, ∀ n ≥ N, Irreducible (genericDet f n) :=
  atoms_of_factor_property (pencilFactorProperty k) f hf h₁

/-- Proposition 3.12. No restriction to the canonical minimal realization. -/
theorem normalizedIrreducible (p : NCPolynomial k) : IrreducibilityAtLevels p :=
  normalizedIrreducible_of_atoms genericAtoms

theorem nonconstantOfNoncomposite (p : NCPolynomial k) (h : Noncomposite p) : Nonconstant p := by
  intro c he
  apply h
  refine ⟨0,Polynomial.X ^ 2 + Polynomial.C c,?_,?_⟩
  · simp
  · simp [he]

/-- Proposition 3.3 in the quantifier order of the paper. -/
theorem genericRS (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Noncomposite p)
    (L : Realization p) (hm : Minimal L) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ E ∉ T, ∀ y, BulkAt p hp E y →
      ∃ b, RegularAt (branch L hp) E b ∧ b.P.PosDef :=
  genericRS_of_levels (normalizedIrreducible p) hp (nonconstantOfNoncomposite p hnc) hnc L hm

/-- Conditional assembly. The outstanding input is exactly PhysicalLoops, displayed
as a premise so that this cannot be mistaken for the unconditional Theorem 1.4. -/
theorem bulk_of_physicalLoops (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hnc : Noncomposite p) (h61 : PhysicalLoops.{u} p) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ β : Beta, (β = .one → RealCoefficients p) →
      ∀ E ∉ T, ∀ y, BulkAt p hp E y →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k β Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp) E y).configuration
          (BourgadeHuang.RationalBulk.sineBetaLaw (betaRational β) (betaRational_pos β) :
            Measure LocalCountingMeasure) :=
  bulk_of_inputs p hp (nonconstantOfNoncomposite p hnc) hnc (minimalExists p)
    (fun hp _ hnc => genericRS p hp hnc) h61

#print axioms genericAtoms
#print axioms normalizedIrreducible
#print axioms genericRS
#print axioms bulk_of_physicalLoops
end PolynomialWigner.Paper45

open Lean in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let mut todo := #[`PolynomialWigner.Paper45.bulk_of_physicalLoops]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "Unknown declaration {n}"
    let some v := info.value? | continue
    for dep in v.getUsedConstants do
      let localOrProject := match env.getModuleIdxFor? dep with
        | none => true
        | some idx =>
          let m := env.header.moduleNames[idx.toNat]!
          (`PolynomialWigner_Paper).isPrefixOf m || (`PolynomialWigner).isPrefixOf m || (`BourgadeHuang).isPrefixOf m
      if localOrProject && !seen.contains dep then todo := todo.push dep
  for n in [`PolynomialWigner.Paper45.minimalExists,
      `PolynomialWigner.Paper45.polynomialCertificate,
      `PolynomialWigner.Paper45.genericRS,
      `PolynomialWigner.Paper45.genericR,
      `PolynomialWigner.Paper45.irreducibleS,
      `PolynomialWigner.Paper45.freeBertini,
      `PolynomialWigner.Paper45.normalizedIrreducible,
      `PolynomialWigner.Paper45.noCommonKernel,
      `PolynomialWigner.Paper45.genericDetIdentity,
      `PolynomialWigner.Paper45.genericAtoms,
      `PolynomialWigner.Paper45.allSizeNilpotence,
      `PolynomialWigner.Paper45.Incidence.divisorAnalysis,
      `PolynomialWigner.Paper45.Incidence.pathDichotomy,
      `PolynomialWigner.Paper45.absoluteIrreducible,
      `PolynomialWigner.Paper45.regular_of_loops, `PolynomialWigner.Paper45.vague_of_rate,
      `PolynomialWigner.Paper45.vanishing_of_rate,
      `PolynomialWigner.imported_loop_equations_characterization,
      `BourgadeHuang.RationalBulk.sineBetaAnchoredLaw_unique] do
    unless seen.contains n do throwError "Missing expected dependency {n}"
  for n in [`PolynomialWigner.polynomial_wigner_theorem_1_4,
      `PolynomialWigner.polynomial_wigner_theorem_1_5,
      `PolynomialWigner.noncomposite_bulk_universality,
      `PolynomialWigner.WignerInput.minimal_approximateHierarchy,
      `PolynomialWigner.WignerInput.polynomialSchur_approximateHierarchy,
      `PolynomialWigner.mesoscopicOverlapMaximum_stochasticallyDominated] do
    if seen.contains n then throwError "Old proof used through {n}"
  logInfo m!"PASS conditional assembly dependency check ({seen.size} declarations)."

