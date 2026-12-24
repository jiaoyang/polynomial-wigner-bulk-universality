import PolynomialWigner.GermPolynomialRelations
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Local bounds for algebraic branches away from polynomial exceptional points

Cauchy's root bound is made uniform in the spectral coordinate wherever the
leading coefficient does not vanish. Thus poles of a branch can occur only
above finitely many real energies.
-/

noncomputable section
open scoped Topology NNReal
open Filter Polynomial
namespace PolynomialWigner

/-- A fixed-degree version of Cauchy's root bound. -/
def bivariateCauchyBound (Q : ℂ[X][X]) (z : ℂ) : ℝ≥0 :=
  (Finset.range Q.natDegree).sup (fun i => ‖(Q.coeff i).eval z‖₊) /
    ‖Q.leadingCoeff.eval z‖₊ + 1

/-- The root bound depends continuously on the spectral coordinate whenever
the leading coefficient is nonzero. -/
theorem continuousAt_bivariateCauchyBound (Q : ℂ[X][X]) (z : ℂ)
    (hLead : Q.leadingCoeff.eval z ≠ 0) : ContinuousAt (bivariateCauchyBound Q) z := by
  apply ContinuousAt.add _ continuousAt_const
  apply ContinuousAt.div
  · exact ContinuousAt.finset_sup_apply (fun i _ => (Q.coeff i).continuousAt.nnnorm)
  · exact Q.leadingCoeff.continuousAt.nnnorm
  · exact nnnorm_ne_zero_iff.mpr hLead

/-- On a neighborhood of a regular coefficient point, all roots of the
bivariate polynomial are bounded by the same finite constant. -/
theorem bivariate_roots_locally_bounded (Q : ℂ[X][X]) (z : ℂ)
    (hLead : Q.leadingCoeff.eval z ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ a : ℂ,
      Q.eval₂ (Polynomial.evalRingHom w) a = 0 → ‖a‖ ≤ C := by
  have hBound := (continuousAt_bivariateCauchyBound Q z hLead).eventually
    (gt_mem_nhds (lt_add_one (bivariateCauchyBound Q z)))
  have hLeading := Q.leadingCoeff.continuousAt.eventually_ne hLead
  refine ⟨(bivariateCauchyBound Q z : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hBound, hLeading] with w hw hLeadw a hRoot
  let p : ℂ[X] := Q.map (Polynomial.evalRingHom w)
  have hpLeading : p.leadingCoeff = Q.leadingCoeff.eval w :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom w) hLeadw
  have hp : p ≠ 0 := by
    intro hp0
    apply hLeadw
    rw [← hpLeading, hp0, Polynomial.leadingCoeff_zero]
  have hpRoot : p.IsRoot a := by
    simpa only [p, Polynomial.IsRoot.def, Polynomial.eval₂_eq_eval_map] using hRoot
  have hpBound : p.cauchyBound = bivariateCauchyBound Q w := by
    simp only [Polynomial.cauchyBound, p,
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom w) hLeadw,
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom w) hLeadw,
      Polynomial.coeff_map, bivariateCauchyBound, Polynomial.coe_evalRingHom]
  have h := hpRoot.norm_lt_cauchyBound hp
  rw [hpBound] at h
  exact le_of_lt (show ‖a‖ < (bivariateCauchyBound Q z : ℝ) + 1 by exact_mod_cast h.trans hw)

/-- Candidate pole energies are real parts of roots of the leading coefficient. -/
def algebraicPoleExceptional (Q : ℂ[X][X]) : Set ℝ :=
  Complex.re '' {z : ℂ | Q.leadingCoeff.IsRoot z}

theorem algebraicPoleExceptional_finite (Q : ℂ[X][X]) (hQ : Q ≠ 0) :
    (algebraicPoleExceptional Q).Finite :=
  (Polynomial.finite_setOf_isRoot (Polynomial.leadingCoeff_ne_zero.mpr hQ)).image Complex.re

/-- Every nonexceptional real energy has a neighborhood on which the whole
algebraic branch is bounded, independently of any assumed boundary limit. -/
theorem algebraic_branch_locally_bounded_off_finite_set (Q : ℂ[X][X]) (hQ : Q ≠ 0)
    (f : ℂ → ℂ) (s : Set ℂ)
    (hRelation : ∀ w ∈ s, Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 (E : ℂ), w ∈ s → ‖f w‖ ≤ C := by
  refine ⟨algebraicPoleExceptional Q, algebraicPoleExceptional_finite Q hQ, fun E hE => ?_⟩
  have hLead : Q.leadingCoeff.eval (E : ℂ) ≠ 0 := by
    intro hzero
    exact hE ⟨(E : ℂ), hzero, Complex.ofReal_re E⟩
  obtain ⟨C, hC, hBound⟩ := bivariate_roots_locally_bounded Q E hLead
  refine ⟨C, hC, ?_⟩
  filter_upwards [hBound] with w hw hws
  exact hw (f w) (hRelation w hws)

end PolynomialWigner
