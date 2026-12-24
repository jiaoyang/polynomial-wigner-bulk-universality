import PolynomialWigner.Minimality
import PolynomialWigner.CanonicalScaledProcess
import PolynomialWigner.CanonicalSpectralRealization
import PolynomialWigner.PolynomialSchurBoundaryNormalization
import PolynomialWigner.AnchoredLawLimit
import PolynomialWigner.LoopEquationsCharacterization
import PolynomialWigner.Integrability

/- Port of the anchored-state argument in OrthogonalHierarchyConvergence.
   The premise is precisely a 1/10 rate with arbitrary positive loss.
   No existing local law, QUE conclusion or hierarchy is used to supply it. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner.Paper45

def LoopRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (β : Beta)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ) : Prop :=
  HierarchyIntegrable μ β x center ∧
  ∀ n : ℕ, ∀ K : Set ℂ, IsCompact K → (∀ w ∈ K, w.im ≠ 0) →
    ∀ c : ℝ, 0 < c → c < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ w ∈ K, ∀ aux : Fin n → ℂ,
        (∀ a, aux a ∈ K) →
        ‖∫ ω, loopIntegrand β (x N ω) center w aux ∂μ‖ ≤ C * (N : ℝ) ^ (-c)

theorem vanishing_of_rate
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : LoopRate μ β (scaledParticles L E σ) center) :
    VanishingAnchoredHierarchy μ β (scaledAnchoredState L E σ center process) := by
  intro n w hw aux haux
  have hK : IsCompact ({w} ∪ Set.range aux) := isCompact_singleton.union (Set.finite_range aux).isCompact
  have hoff : ∀z∈({w} ∪ Set.range aux),z.im≠0 := by
    intro z hz
    rcases hz with hz | ⟨j,rfl⟩
    · simpa only [Set.mem_singleton_iff.mp hz] using hw
    · exact haux j
  obtain ⟨C, _, hb⟩ := h.2 n _ hK hoff (1/20) (by norm_num) (by norm_num)
  have ht : Tendsto (fun N => ∫ ω, loopIntegrand β (scaledParticles L E σ N ω) center w aux ∂μ)
      atTop (𝓝 0) := by
    apply BourgadeHuang.tendsto_zero_of_polynomial_rate _ (C:=C) (show (0 : ℝ) < 1/20 by norm_num)
    filter_upwards [hb] with N hN
    exact hN w (Set.mem_union_left _ (Set.mem_singleton w)) aux
      (fun j => Set.mem_union_right _ (Set.mem_range_self j))
  convert ht using 1
  ext N
  apply integral_congr_ae
  exact Eventually.of_forall (fun ω => anchoredLoopIntegrand_eq_finite β
    (scaledParticles L E σ N ω) center (process.configuration N ω)
    (process.measure_eq N ω) hw haux)

theorem vague_of_rate
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : LoopRate μ β (scaledParticles L E σ) center) :
    VagueLawConverges μ process.configuration
      (BourgadeHuang.RationalBulk.sineBetaLaw (betaRational β) (betaRational_pos β) :
        Measure LocalCountingMeasure) :=
  (imported_loop_equations_characterization μ β
    (scaledAnchoredState L E σ center process)
    (measurable_scaledAnchoredState L E σ center process)
    (fun N q => integrable_microscopicResolvent_norm_pow
      (measurable_scaledParticles L E σ N) center (w:=Complex.I) (by simp) q)
    (vanishing_of_rate L E σ center process h)).2

#print axioms vanishing_of_rate
#print axioms vague_of_rate

open scoped ComplexOrder
universe u
variable {k : ℕ}

/-- Explicit Stieltjes limit. y is πρ(E). -/
def BulkAt (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (E y : ℝ) : Prop :=
  0 < y ∧ Tendsto (fun η : ℝ =>
    (∫ x, ((x : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹
      ∂(fockSpectralLaw p hp : Measure ℝ)).im) (𝓝[>] 0) (𝓝 y)

/-- The actual data in Definition 2.1, with an explicitly indexed auxiliary space. -/
structure Realization (p : NCPolynomial k) where
  d : ℕ
  P : Pencil k (Fintype.card (Fin d))
  S : P.PolynomialSchurRealization (κ:=Fin d) p

def Minimal {p : NCPolynomial k} (L : Realization p) : Prop :=
  ∃ t : ℂ, t ≠ constantTerm p ∧ (L.P.constant t).det ≠ 0 ∧
    let A := fun r => Matrix.toLin' ((L.P.constant t)⁻¹ * L.P.K r)
    let b := fun i => (L.P.constant t)⁻¹ i 0
    DescriptorReachable A b ∧ Observable A (LinearMap.proj 0)

def RealPencil {p : NCPolynomial k} (L : Realization p) : Prop :=
  (∀ i j, star (L.P.K₀ i j) = L.P.K₀ i j) ∧ ∀ r i j, star (L.P.K r i j) = L.P.K r i j

/-- Three open inputs. None is asserted as a theorem in this file. -/
def Existence (p : NCPolynomial k) : Prop :=
  SelfAdjointPolynomial p → ∃ L : Realization p, Minimal L ∧ (RealCoefficients p → RealPencil L)

def GenericRS (p : NCPolynomial k) : Prop :=
  ∀ hp : SelfAdjointPolynomial p, Nonconstant p → Noncomposite p →
    ∀ L : Realization p, Minimal L → ∃ T : Set ℝ, T.Finite ∧
      ∀ E ∉ T, ∀ y, BulkAt p hp E y → ∃ b, RegularAt (L.S.fockSchurRealization hp).dysonData E b ∧
        b.P.PosDef

def PhysicalLoops (p : NCPolynomial k) : Prop :=
  ∀ hp : SelfAdjointPolynomial p, Nonconstant p → ∀ L : Realization p, ∀ E b,
    RegularAt (L.S.fockSchurRealization hp).dysonData E b → b.P.PosDef →
    ∀ β : Beta, (β = .one → RealCoefficients p) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : WignerInput k β Ω μ),
      LoopRate μ β (scaledParticles (canonicalSpectralRealization W p hp) E b.sigma) b.center

/-- Conditional version of 6.3. The loop hypothesis is explicit, independent
of noncompositeness, minimality and the choice of a real pencil. -/
theorem regular_of_loops (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hn : Nonconstant p) (loops : PhysicalLoops.{u} p)
    (L : Realization p) (E y : ℝ) (hy : BulkAt p hp E y) (b : BoundaryData (Fintype.card (Fin L.d)))
    (hreg : RegularAt (L.S.fockSchurRealization hp).dysonData E b) (hpos : b.P.PosDef)
    (β : Beta) (hr : β = .one → RealCoefficients p)
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : WignerInput k β Ω μ) :
    VagueLawConverges μ
      (canonicalScaledProcess (canonicalSpectralRealization W p hp) E y).configuration
      (BourgadeHuang.RationalBulk.sineBetaLaw (betaRational β) (betaRational_pos β) :
        Measure LocalCountingMeasure) := by
  have hρ : fockSpectralDensity p hp E = y / Real.pi :=
    congrArg (fun t : ℝ => t / Real.pi) hy.2.limUnder_eq
  have he : b.sigma = y := by
    rw [L.S.sigma_eq_fockSpectralDensity hp E b hreg, hρ, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [← he]
  exact vague_of_rate _ E b.sigma b.center _ (loops hp hn L E b hreg hpos β hr Ω μ W)

/-- Composition test only. The three named proof obligations stay visible.
No call to either existing bulk universality endpoint. -/
theorem bulk_of_inputs (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hn : Nonconstant p) (hnc : Noncomposite p)
    (h29 : Existence p) (h33 : GenericRS p) (h61 : PhysicalLoops.{u} p) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ β : Beta, (β = .one → RealCoefficients p) →
      ∀ E ∉ T, ∀ y, BulkAt p hp E y →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k β Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp) E y).configuration
          (BourgadeHuang.RationalBulk.sineBetaLaw (betaRational β) (betaRational_pos β) :
            Measure LocalCountingMeasure) := by
  obtain ⟨L, hmin, _⟩ := h29 hp
  obtain ⟨T, hT, hg⟩ := h33 hp hn hnc L hmin
  refine ⟨T,hT,?_⟩
  intro β hr E he y hy Ω _ μ _ W
  obtain ⟨b,hreg,hpos⟩ := hg E he y hy
  exact regular_of_loops p hp hn h61 L E y hy b hreg hpos β hr Ω μ W

#print axioms regular_of_loops
#print axioms bulk_of_inputs
end PolynomialWigner.Paper45

/- A regression check for the conditional assembly. Traverse proof values
within the two package families, including private helpers by module.
Only the listed declarations are screened. This does not discharge inputs. -/
open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut todo := #[`PolynomialWigner.Paper45.bulk_of_inputs]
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
          (`PolynomialWigner).isPrefixOf m || (`BourgadeHuang).isPrefixOf m
      if localOrProject && !seen.contains dep then todo := todo.push dep
  for n in [`PolynomialWigner.Paper45.regular_of_loops, `PolynomialWigner.Paper45.vague_of_rate,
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

