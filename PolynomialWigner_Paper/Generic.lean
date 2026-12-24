import PolynomialWigner_Paper.LoopBridge
import PolynomialWigner.PolynomialSchurRegularity
import PolynomialWigner.FockSchurInfinityRate
import PolynomialWigner.FreeBertiniTheorem
import PolynomialWigner.BoundaryStability

/-! The physical branch and the exceptional set for a *given* pencil. -/
noncomputable section
open scoped Topology ComplexOrder
open Filter MeasureTheory Asymptotics
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ} {p : NCPolynomial k} (L : Realization p) (hp : SelfAdjointPolynomial p)

abbrev branch := (L.S.fockSchurRealization hp).dysonData

/-- Lemma 3.1. The limit is the compressed auxiliary inverse, defined by FockSchurRealization.limit. -/
theorem physicalMDE :
    let S := L.S.fockSchurRealization hp
    (∀ z : ℂ, z.im ≠ 0 → AnalyticAt ℂ S.M z) ∧
    (∀ z, S.M (star z) = (S.M z).conjTranspose) ∧
    (∀ z : ℂ, 0 < z.im → (hermitianImag (S.M z)).PosSemidef) ∧
    (∀ z : ℂ, z.im ≠ 0 → S.M z 0 0 =
      ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ)) ∧
    (∀ z : ℂ, z.im ≠ 0 → (S.M z).det ≠ 0 ∧
      (S.M z)⁻¹ = L.P.constant z - L.P.variance (S.M z)) ∧
    S.limit.conjTranspose = S.limit ∧
    (fun z => S.M z - S.limit) =O[cocompact ℂ] (fun z : ℂ => z⁻¹) := by
  let S := L.S.fockSchurRealization hp
  exact ⟨S.analyticAt_M, S.M_reflection, S.imaginary_posSemidef,
    fun z hz => (S.physical_entry z).trans (fockSpectralLaw_stieltjes p hp z hz),
    fun z hz => ⟨S.M_det_ne_zero z hz, S.M_dyson z hz⟩,
    S.limit_hermitian, S.M_sub_limit_isBigO⟩

/-- Proposition 3.8, including all heights and even nonbulk real energies. -/
theorem genericR : ∃ T : Set ℝ, T.Finite ∧ ∀ E ∉ T, ConditionR (branch L hp) E :=
  L.S.conditionR_outside_finite_set hp

/-- Lemma 3.9. The irreducibility assumption contains invertibility of K₀ - EJ. -/
theorem irreducibleS (E y : ℝ) (hy : BulkAt p hp E y)
    (hR : ConditionR (branch L hp) E) (hi : NormalizedIrreducible L.P E) :
    let D := branch L hp
    let b := physicalBoundaryData D E
    RegularAt D E b ∧ b.P.PosDef ∧ b.sigma = y ∧
    MatrixTupleIrreducible (fun r => b.plus * L.P.K r) := by
  let S := L.S.fockSchurRealization hp
  let D := branch L hp
  let b := physicalBoundaryData D E
  have hst := (physicalMDE L hp).2.2.2.1
  have he : dysonBoundaryDensity D E = y / Real.pi := by
    rw [← conditionR_density_eq_stieltjesBoundaryDensity D (fockSpectralLaw p hp : Measure ℝ)
      (fun z hz => hst z hz.ne') E hR S.upperHolomorphic]
    exact congrArg (fun t : ℝ => t / Real.pi) hy.2.limUnder_eq
  have hpos : 0 < dysonBoundaryDensity D E := he.symm ▸ div_pos hy.1 Real.pi_pos
  obtain ⟨_,hs,hl⟩ := conditionR_physicalBoundaryData D E hR S.upperHolomorphic
    S.imaginary_posSemidef hpos
  obtain ⟨hpd,hS⟩ := conditionS_of_normalizedIrreducible_of_tendsto L.P D E b hi hl
  refine ⟨⟨hR,hS,hl⟩,hpd,hs.trans ?_,?_⟩
  · rw [he, mul_div_cancel₀ _ Real.pi_ne_zero]
  have hd := boundaryDyson_of_tendsto L.P D E b hl
  apply matrix_dyson_tuple_irreducible b.plus (L.P.constant E)
    (boundary_plus_isUnit L.P E b hd)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hi.1)) L.P.K _
    (normalizedIrreducible_euclidean L.P E hi)
  have inv := Matrix.inv_eq_left_inv hd
  change b.plus⁻¹ = L.P.constant E - L.P.variance b.plus at inv
  rw [inv]
  exact (sub_add_cancel _ _).symm

/-- Theorem 3.11(a), over the original free algebra over the complex numbers. -/
theorem freeBertini (p : NCPolynomial k) (h : Noncomposite p) :
    ∃ T : Set ℂ, T.Finite ∧ ∀ z ∉ T, Irreducible (p - algebraMap ℂ (NCPolynomial k) z) := by
  have hn : Nonconstant p := by
    intro c he
    apply h
    refine ⟨0, Polynomial.X ^ 2 + Polynomial.C c, ?_, ?_⟩
    · simp
    · simp [he]
  exact noncomposite_irreducible_complex_levels p hn h

/-- Open interface for Proposition 3.12. -/
def IrreducibilityAtLevels (p : NCPolynomial k) : Prop :=
  ∀ L : Realization p, Minimal L → ∀ E : ℝ, (E:ℂ) ≠ constantTerm p →
    Irreducible (p - algebraMap ℂ (NCPolynomial k) (E:ℂ)) → NormalizedIrreducible L.P E

/-- Assembly of Proposition 3.3 from 3.12, with the exceptional set chosen before E or W. -/
theorem genericRS_of_levels (levels : IrreducibilityAtLevels p) : GenericRS p := by
  intro hp _ hnc L hmin
  obtain ⟨U,hU,hu⟩ := genericR L hp
  obtain ⟨T,hT,ht⟩ := freeBertini p hnc
  refine ⟨U ∪ insert (constantTerm p).re (Complex.ofReal ⁻¹' T),
    hU.union ((hT.preimage Complex.ofReal_injective.injOn).insert _), ?_⟩
  intro E he y hy
  have hr := hu E (fun h => he (Or.inl h))
  have hn : (E:ℂ) ≠ constantTerm p := by
    intro h
    exact he (Or.inr (Or.inl (by simpa using congrArg Complex.re h)))
  have hi := levels L hmin E hn (ht E (fun h => he (Or.inr (Or.inr h))))
  have hh := irreducibleS L hp E y hy hr hi
  exact ⟨_, hh.1, hh.2.1⟩

#print axioms physicalMDE
#print axioms genericR
#print axioms irreducibleS
#print axioms freeBertini
#print axioms genericRS_of_levels
end PolynomialWigner.Paper45
