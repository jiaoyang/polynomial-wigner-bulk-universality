import PolynomialWigner.CascadeFactorization
import PolynomialWigner.FreePolynomialSeriesProduct

/-! An invariant subspace of the reciprocal of a minimal nilpotent realization
produces two literal, nonconstant free-polynomial factors.  Consequently an
irreducible transfer polynomial has an irreducible reciprocal tuple. -/
noncomputable section
namespace PolynomialWigner

variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

theorem exists_nonconstant_factors_of_feedback_invariant
    (N : Fin k → Module.End ℂ V) (b : Fin k → V) (c : V →ₗ[ℂ] ℂ)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c)
    (W : Submodule ℂ V) (hW : TupleInvariant (feedbackTuple N b c) W)
    (hWbot : W ≠ ⊥) (hWtop : W ≠ ⊤) :
    ∃ f g : NCPolynomial k, nilpotentFMPolynomial N b c n hn = f*g ∧
      Nonconstant f ∧ Nonconstant g := by
  classical
  obtain ⟨S,hS,hc⟩ := exists_nilpotent_invariant_complement_of_feedback N b c n hn hr ho W hW
  obtain ⟨⟨hWn,hWr,hWo⟩,hSn,hSr,hSo⟩ :=
    complement_systems_minimal_nilpotent N b c n hn hr ho W S hc hW hS
  have hSbot : S ≠ ⊥ := by
    intro hs
    apply hWtop
    simpa [hs] using hc.sup_eq_top
  letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWbot
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hSbot
  let f := nilpotentFMPolynomial (complementTuple N S W hc.symm)
    (complementInput b S W hc.symm) (complementOutput c S) n hSn
  let g := nilpotentFMPolynomial (complementTuple N W S hc)
    (complementInput b W S hc) (complementOutput c W) n hWn
  refine ⟨f,g,?_,nilpotentFMPolynomial_nonconstant _ _ _ _ _ hSr hSo,
    nilpotentFMPolynomial_nonconstant _ _ _ _ _ hWr hWo⟩
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Fin k)).injective
  apply Finsupp.ext
  intro w
  change freeCoefficients (nilpotentFMPolynomial N b c n hn) w = freeCoefficients (f*g) w
  rw [freeCoefficients_mul_wordConvolution]
  have hfcoeff : (freeCoefficients f : List (Fin k) → ℂ) = fun w =>
      wordSeriesUnit w+fmWordSeries (complementTuple N S W hc.symm)
        (complementInput b S W hc.symm) (complementOutput c S) w := by
    funext w
    exact freeCoefficients_nilpotentFMPolynomial _ _ _ _ _ w
  have hgcoeff : (freeCoefficients g : List (Fin k) → ℂ) = fun w =>
      wordSeriesUnit w+fmWordSeries (complementTuple N W S hc)
        (complementInput b W S hc) (complementOutput c W) w := by
    funext w
    exact freeCoefficients_nilpotentFMPolynomial _ _ _ _ _ w
  rw [hfcoeff,hgcoeff,freeCoefficients_nilpotentFMPolynomial]
  exact congrFun (fmWordSeries_complement_product N b c W S hc hW hS) w

/-- The reciprocal irreducibility criterion, proved by constructing and
excluding nonconstant factors; no free-locus theorem is assumed. -/
theorem feedbackTuple_irreducible_of_irreducible_nilpotentFMPolynomial
    (N : Fin k → Module.End ℂ V) (b : Fin k → V) (c : V →ₗ[ℂ] ℂ)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c)
    (hi : Irreducible (nilpotentFMPolynomial N b c n hn)) :
    TupleIrreducible (feedbackTuple N b c) := by
  intro W hW
  by_cases hb : W = ⊥
  · exact Or.inl hb
  by_cases ht : W = ⊤
  · exact Or.inr ht
  obtain ⟨f,g,hfg,hf,hg⟩ :=
    exists_nonconstant_factors_of_feedback_invariant N b c n hn hr ho W hW hb ht
  exact False.elim (((irreducible_freePolynomial_iff _).mp hi).2 f g hfg ⟨hf,hg⟩)

end PolynomialWigner
