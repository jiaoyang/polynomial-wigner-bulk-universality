import PolynomialWigner.FockDensity
import PolynomialWigner.MinimalPolynomialGrowth
import PolynomialWigner.LinearPolynomialIrreducibility
import PolynomialWigner.MinimalPencilIrreducibility
import PolynomialWigner.FreeQuadraticBertini
import PolynomialWigner.FreeBertiniTheorem
import PolynomialWigner.BoundaryStability
import PolynomialWigner.ProjectedStability

/-! One canonical minimal pencil simultaneously carries the actual physical
Dyson branch, its spectral law and boundary density, finite exceptional-set
regularity, and size-uniform polynomial inverse growth. The proved general
free Bertini theorem supplies mixed regularity for every noncomposite
polynomial, without a degree restriction or an irreducibility assumption. -/
noncomputable section
open scoped Topology BigOperators ComplexOrder
open Filter MeasureTheory Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1200000
variable {k d : ℕ}

/-- The local all-height bounds in Condition R are uniform when the real
parts lie in an arbitrary compact set of regular energies. -/
theorem conditionR_uniform_on_compact {L : Pencil k d} (D : DysonData L)
    {K : Set ℝ} (hK : IsCompact K) (hR : ∀ E ∈ K, ConditionR D E) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ K → 0 < z.im →
      ‖D.M z‖ ≤ C ∧ ‖(D.M z)⁻¹‖ ≤ C * (1+‖z‖) ∧
      StableWithBound (L.stability (D.M z) (D.M z)) C := by
  classical
  choose δ C hδ hC hb using (fun E : K => hR E E.property)
  have hcover : K ⊆ ⋃ E : K, Metric.ball (E : ℝ) (δ E) := by
    intro E hE
    exact mem_iUnion.mpr ⟨⟨E,hE⟩, by simpa using hδ ⟨E,hE⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun E : K => Metric.ball (E : ℝ) (δ E))
    (fun _ => Metric.isOpen_ball) hcover
  let C' := (∑ E ∈ t, C E) + 1
  have hsum : 0 ≤ ∑ E ∈ t, C E := Finset.sum_nonneg (fun E _ => (hC E).le)
  have hCC (E : K) (hE : E ∈ t) : C E ≤ C' :=
    (Finset.single_le_sum (fun E _ => (hC E).le) hE).trans (by dsimp [C']; linarith)
  refine ⟨C', by dsimp [C']; linarith, ?_⟩
  intro z hz hi
  obtain ⟨E,hE,hzE⟩ := mem_iUnion₂.mp (ht hz)
  have hzδ : |z.re - (E : ℝ)| < δ E := by simpa only [Metric.mem_ball, Real.dist_eq] using hzE
  obtain ⟨hM,hMi,hB⟩ := hb E z hzδ hi
  exact ⟨hM.trans (hCC E hE), hMi.trans (mul_le_mul_of_nonneg_right (hCC E hE) (by positivity)),
    hB.mono (hCC E hE)⟩

/-- Proved deterministic properties of a single minimal physical pencil.
The constructor below supplies every field from the polynomial itself. -/
structure MinimalDeterministicData (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (L : Pencil k d) (D : DysonData L) where
  nonconstant : Nonconstant p
  realizes : L.Realizes p
  minimal_dimension : d + 1 = Module.finrank ℂ (PolynomialMinimalState p)
  irreducible_level : ∀ E : ℝ, (E:ℂ) ≠ constantTerm p →
    Irreducible (p-algebraMap ℂ (NCPolynomial k) (E:ℂ)) → NormalizedIrreducible L E
  holomorphic : UpperHolomorphic D
  imaginary_posSemidef : ∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef
  stieltjes : ∀ z : ℂ, z.im ≠ 0 → D.M z 0 0 =
    ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ)
  auxiliary_limit : ∃ Mlimit : InternalMatrix d,
    Mlimit.conjTranspose = Mlimit ∧ Tendsto D.M (cocompact ℂ) (𝓝 Mlimit) ∧
      JointlyNilpotentAt (fun r => Mlimit * L.K r) (freeDegree p + 1)
  exceptional : Set ℝ
  exceptional_finite : exceptional.Finite
  conditionR : ∀ E ∉ exceptional, ConditionR D E
  uniform_inverse_growth : ∀ (z : ℕ → ℂ), (∀ N, (z N).im ≠ 0) →
    ∀ M : ℝ, 0 ≤ M → ∀ e : ℕ, (∀ N, 0 < N → |(z N).im|⁻¹ ≤ M * (N : ℝ)^e) →
      UniformEntryBound k (fun N => Fin (d+1) × Fin N) (fun N => Fin (d+1) × Fin N)
        (fun N x => (L.evaluate (z N) (hermitianMatricesFromEntries x))⁻¹)

namespace MinimalDeterministicData
variable {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {L : Pencil k d} {D : DysonData L}
    (A : MinimalDeterministicData p hp L D)

include A in
theorem stieltjes_upper (z : ℂ) (hz : 0 < z.im) : D.M z 0 0 =
    ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ) := A.stieltjes z (ne_of_gt hz)

theorem density_eq_boundary (E : ℝ) (hE : E ∉ A.exceptional) :
    fockSpectralDensity p hp E = dysonBoundaryDensity D E :=
  conditionR_density_eq_stieltjesBoundaryDensity D _ A.stieltjes_upper E (A.conditionR E hE) A.holomorphic

theorem density_analytic : AnalyticOnNhd ℝ (fockSpectralDensity p hp) A.exceptionalᶜ :=
  fun E hE => conditionR_analyticAt_stieltjesBoundaryDensity D _ A.stieltjes_upper E
    (A.conditionR E hE) A.holomorphic

theorem density_nonneg (E : ℝ) (hE : E ∉ A.exceptional) : 0 ≤ fockSpectralDensity p hp E := by
  rw [A.density_eq_boundary E hE]
  exact conditionR_boundaryDensity_nonneg D E (A.conditionR E hE) A.holomorphic A.imaginary_posSemidef

theorem physical_boundary (E : ℝ) (hE : E ∉ A.exceptional)
    (hρ : 0 < fockSpectralDensity p hp E) :
    (physicalBoundaryData D E).plus = dysonBoundaryValue D E ∧
    (physicalBoundaryData D E).sigma = Real.pi * fockSpectralDensity p hp E ∧
    Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (physicalBoundaryData D E).plus) := by
  rw [A.density_eq_boundary E hE] at hρ ⊢
  exact conditionR_physicalBoundaryData D E (A.conditionR E hE) A.holomorphic A.imaginary_posSemidef hρ

/-- This is equality with the actual polynomial Fock probability measure on
the same exceptional-set complement used for matrix regularity. -/
theorem density_measure :
    (fockSpectralLaw p hp : Measure ℝ).restrict A.exceptionalᶜ =
      (fockDensityMeasure p hp).restrict A.exceptionalᶜ :=
  conditionR_stieltjes_density_on_set D (fockSpectralLaw p hp : Measure ℝ) A.stieltjes_upper
    (measurable_fockSpectralDensity p hp A.nonconstant) A.holomorphic A.exceptionalᶜ A.conditionR

/-- Any remaining singular part of this same spectral law is supported on
its already constructed finite exceptional set. -/
theorem density_decomposition : (fockSpectralLaw p hp : Measure ℝ) =
    fockDensityMeasure p hp + (fockSpectralLaw p hp : Measure ℝ).restrict A.exceptional := by
  have hz : fockDensityMeasure p hp A.exceptional = 0 :=
    withDensity_absolutelyContinuous volume _ (A.exceptional_finite.measure_zero volume)
  have hν : (fockDensityMeasure p hp).restrict A.exceptionalᶜ = fockDensityMeasure p hp := by
    have hh := Measure.restrict_compl_add_restrict (μ := fockDensityMeasure p hp)
      A.exceptional_finite.measurableSet
    rwa [Measure.restrict_zero_set hz, add_zero] at hh
  rw [← hν, ← A.density_measure]
  exact (Measure.restrict_compl_add_restrict A.exceptional_finite.measurableSet).symm

/-- The exact mixed density-mode conclusion needs only normalized
irreducibility; every analytic and boundary input was constructed above. -/
theorem regularAt (E : ℝ) (hE : E ∉ A.exceptional)
    (hρ : 0 < fockSpectralDensity p hp E) (hi : NormalizedIrreducible L E) :
    (physicalBoundaryData D E).P.PosDef ∧ RegularAt D E (physicalBoundaryData D E) := by
  have hlim := (A.physical_boundary E hE hρ).2.2
  have hS := conditionS_of_normalizedIrreducible_of_tendsto L D E (physicalBoundaryData D E) hi hlim
  exact ⟨hS.1,A.conditionR E hE,hS.2,hlim⟩

/-- A finite algebraic exceptional set combines with the already constructed
finite analytic set, without changing the pencil, branch, or density. -/
theorem regularAt_outside_union (T : Set ℝ) (hT : T.Finite)
    (hi : ∀ E ∉ T, NormalizedIrreducible L E) :
    (A.exceptional ∪ T).Finite ∧ ∀ E ∉ A.exceptional ∪ T,
      0 < fockSpectralDensity p hp E →
      (physicalBoundaryData D E).P.PosDef ∧ RegularAt D E (physicalBoundaryData D E) := by
  refine ⟨A.exceptional_finite.union hT, ?_⟩
  intro E hE hρ
  exact A.regularAt E (fun h => hE (Or.inl h)) hρ (hi E (fun h => hE (Or.inr h)))

include A in
/-- The algebraic criterion is already proved for this same pencil.  Its
exceptional set is the reducible scalar levels plus the scalar constant. -/
theorem normalized_irreducible_outside_levels (T : Set ℝ)
    (hi : ∀ E ∉ T, Irreducible (p-algebraMap ℂ (NCPolynomial k) (E:ℂ)))
    (E : ℝ) (hE : E ∉ insert (constantTerm p).re T) : NormalizedIrreducible L E := by
  apply A.irreducible_level E
  · intro he
    apply hE
    exact Set.mem_insert_iff.mpr (Or.inl (by simpa using congrArg Complex.re he))
  · exact hi E (fun h => hE (Set.mem_insert_of_mem _ h))

/-- Full mixed bulk regularity reduces to finitely many reducible literal
polynomial levels; normalized pencil irreducibility is derived internally. -/
theorem regularAt_outside_levels (T : Set ℝ) (hT : T.Finite)
    (hi : ∀ E ∉ T, Irreducible (p-algebraMap ℂ (NCPolynomial k) (E:ℂ))) :
    (A.exceptional ∪ insert (constantTerm p).re T).Finite ∧
      ∀ E ∉ A.exceptional ∪ insert (constantTerm p).re T,
        0 < fockSpectralDensity p hp E →
        (physicalBoundaryData D E).P.PosDef ∧ RegularAt D E (physicalBoundaryData D E) :=
  A.regularAt_outside_union (insert (constantTerm p).re T) (hT.insert _)
    (A.normalized_irreducible_outside_levels T hi)

/-- General free Bertini supplies the finite algebraic exceptional set for
this already chosen pencil. Every analytic and algebraic property therefore
holds for the same physical branch and spectral density. -/
theorem noncomposite_regularAt_outside_finite_set (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ A.exceptional⊆T ∧
      (∀E∉T,NormalizedIrreducible L E) ∧
      ∀E∉T,0<fockSpectralDensity p hp E →
        (physicalBoundaryData D E).P.PosDef ∧ RegularAt D E (physicalBoundaryData D E) := by
  obtain ⟨T,hT,hi⟩ := noncomposite_irreducible_real_levels p A.nonconstant hncmp
  have hh := A.regularAt_outside_levels T hT hi
  refine ⟨A.exceptional ∪ insert (constantTerm p).re T,hh.1,Set.subset_union_left,?_,hh.2⟩
  intro E hE
  exact A.normalized_irreducible_outside_levels T hi E (fun h=>hE (Or.inr h))

/-- Same-sign matrix and inverse stability bounds hold at all heights with
one constant on any compact set of regular real energies. -/
theorem uniform_same_sign {K : Set ℝ} (hK : IsCompact K) (hKE : K ⊆ A.exceptionalᶜ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ K → 0 < z.im →
      ‖D.M z‖ ≤ C ∧ ‖(D.M z)⁻¹‖ ≤ C * (1+‖z‖) ∧
      StableWithBound (L.stability (D.M z) (D.M z)) C :=
  conditionR_uniform_on_compact D hK (fun E hE => A.conditionR E (hKE hE))

/-- One bound controls every right-hand side orthogonal to the density mode,
for each of the two mixed-sign transposed stability equations. -/
theorem mixed_transposed_bounds (E : ℝ) (hE : E ∉ A.exceptional)
    (hρ : 0 < fockSpectralDensity p hp E) (hi : NormalizedIrreducible L E) :
    let b := physicalBoundaryData D E
    (∃ C : ℝ, 0 < C ∧ ∀ B, Matrix.trace (b.P * B) = 0 →
      ∃ R, R - L.variance (b.minus * R * b.plus) = B ∧ ‖R‖ ≤ C * ‖B‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ B, Matrix.trace (b.P * B) = 0 →
      ∃ R, R - L.variance (b.plus * R * b.minus) = B ∧ ‖R‖ ≤ C * ‖B‖) :=
  ((A.regularAt E hE hρ hi).2.2.1).transposedStability_bounded

end MinimalDeterministicData

/-- All deterministic objects are constructed for the same explicit canonical
minimal pencil and the same concrete Fock Schur realization. -/
theorem minimalFockSchurRealization_deterministicData
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    Nonempty (MinimalDeterministicData p hp (polynomialMinimalPencil p hp b₀ hb hr hs B)
      (minimalFockSchurRealization p hp b₀ hN hb hr ho hs B).dysonData) := by
  let S := minimalFockSchurRealization p hp b₀ hN hb hr ho hs B
  obtain ⟨T,hT,hR⟩ := minimalFockSchurRealization_conditionR_outside_finite_set p hp b₀ hN hb hr ho hs B
  refine ⟨{
    nonconstant := hnc
    realizes := polynomialMinimalPencil_realizes p hp b₀ hN hb hr ho hs B
    minimal_dimension := ?_
    irreducible_level := polynomialMinimalPencil_normalizedIrreducible p hp b₀ hN hb hr ho hs B
    holomorphic := S.upperHolomorphic
    imaginary_posSemidef := S.imaginary_posSemidef
    stieltjes := ?_
    auxiliary_limit := ⟨S.limit,S.limit_hermitian,S.tendsto_M,
      minimalFockSchurRealization_limit_jointlyNilpotent p hp b₀ hN hb hr ho hs B⟩
    exceptional := T
    exceptional_finite := hT
    conditionR := hR
    uniform_inverse_growth := polynomialMinimalPencil_uniformEntryBound_inverse_family p hp b₀ hN hb hr ho hs B
  }⟩
  · have he := Module.finrank_eq_card_basis (descriptorSchurBasis b₀ _ hb B)
    simpa [Fintype.card_sum, Nat.add_comm] using he.symm
  · intro z hz
    change S.M z 0 0 = _
    rw [S.physical_entry]
    exact fockSpectralLaw_stieltjes p hp z hz

/-- One minimal pencil simultaneously satisfies every constructed deterministic
conclusion; no second existential choice of pencil is used for growth bounds. -/
theorem exists_minimal_deterministic_assembly
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    ∃ d : ℕ, ∃ L : Pencil k d, ∃ D : DysonData L, Nonempty (MinimalDeterministicData p hp L D) := by
  classical
  obtain ⟨b₀,hN,hb,hr,ho,hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  let B := Module.finBasis ℂ (LinearMap.ker (polynomialReciprocalOutput p))
  exact ⟨_,polynomialMinimalPencil p hp b₀ hb hr hs B,
    (minimalFockSchurRealization p hp b₀ hN hb hr ho hs B).dysonData,
    minimalFockSchurRealization_deterministicData p hp hnc b₀ hN hb hr ho hs B⟩

/-- Arbitrary-degree nonconstant, noncomposite self-adjoint free polynomials
have one actual minimal physical pencil with all deterministic conclusions
and full mixed regularity outside one finite exceptional set. -/
theorem exists_minimal_deterministic_assembly_noncomposite
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃d : ℕ,∃L : Pencil k d,∃D : DysonData L,
      ∃A : MinimalDeterministicData p hp L D,∃T : Set ℝ,
        T.Finite ∧ A.exceptional⊆T ∧ (∀E∉T,NormalizedIrreducible L E) ∧
        ∀E∉T,0<fockSpectralDensity p hp E →
          (physicalBoundaryData D E).P.PosDef ∧ RegularAt D E (physicalBoundaryData D E) := by
  obtain ⟨d,L,D,⟨A⟩⟩ := exists_minimal_deterministic_assembly p hp hnc
  obtain ⟨T,hT,hAT,hi,hR⟩ := A.noncomposite_regularAt_outside_finite_set hncmp
  exact ⟨d,L,D,A,T,hT,hAT,hi,hR⟩

/-- In the affine case the remaining algebraic input is also proved. The same
canonical minimal construction therefore has full regular bulk boundary data
outside a finite set, without assuming normalized irreducibility. -/
theorem exists_minimal_deterministic_assembly_affine
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (hdeg : freeDegree p ≤ 1) :
    ∃ d : ℕ, ∃ L : Pencil k d, ∃ D : DysonData L,
      ∃ A : MinimalDeterministicData p hp L D, ∃ T : Set ℝ,
        T.Finite ∧ A.exceptional ⊆ T ∧ ∀ E ∉ T, 0 < fockSpectralDensity p hp E →
          (physicalBoundaryData D E).P.PosDef ∧ RegularAt D E (physicalBoundaryData D E) := by
  classical
  obtain ⟨b₀,hN,hb,hr,ho,hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  let B := Module.finBasis ℂ (LinearMap.ker (polynomialReciprocalOutput p))
  let L := polynomialMinimalPencil p hp b₀ hb hr hs B
  let D := (minimalFockSchurRealization p hp b₀ hN hb hr ho hs B).dysonData
  obtain ⟨A⟩ := minimalFockSchurRealization_deterministicData p hp hnc b₀ hN hb hr ho hs B
  have hi : ∀ E : ℝ, E ∉ ({(constantTerm p).re} : Set ℝ) → NormalizedIrreducible L E := by
    intro E hE
    apply polynomialMinimalPencil_normalizedIrreducible_of_freeDegree_le_one p hp hdeg b₀ hb hr ho hs B E
    intro he
    apply hE
    exact congrArg Complex.re he
  have hh := A.regularAt_outside_union {(constantTerm p).re} (Set.finite_singleton _) hi
  exact ⟨_,L,D,A,A.exceptional ∪ {(constantTerm p).re},hh.1,Set.subset_union_left,hh.2⟩

/-- The nonlinear quadratic case has a completely proved algebraic
exceptional set.  All deterministic conclusions hold on one actual minimal
pencil without a supplied irreducibility hypothesis. -/
theorem exists_minimal_deterministic_assembly_quadratic
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) (hdeg : freeDegree p ≤ 2) :
    ∃ d : ℕ, ∃ L : Pencil k d, ∃ D : DysonData L,
      ∃ A : MinimalDeterministicData p hp L D, ∃ T : Set ℝ,
        T.Finite ∧ A.exceptional ⊆ T ∧ ∀ E ∉ T, 0 < fockSpectralDensity p hp E →
          (physicalBoundaryData D E).P.PosDef ∧ RegularAt D E (physicalBoundaryData D E) := by
  obtain ⟨T,hT,hi⟩ := quadratic_noncomposite_irreducible_real_levels p hnc hncmp hdeg
  obtain ⟨d,L,D,⟨A⟩⟩ := exists_minimal_deterministic_assembly p hp hnc
  have hh := A.regularAt_outside_levels T hT hi
  exact ⟨d,L,D,A,A.exceptional ∪ insert (constantTerm p).re T,hh.1,Set.subset_union_left,hh.2⟩

end PolynomialWigner
