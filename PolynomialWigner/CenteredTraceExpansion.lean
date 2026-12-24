import PolynomialWigner.CenteredColoredWalks
import PolynomialWigner.MixedWordConjugation

/-! Exact centered trace moment expansion into actual overlapping walk families. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

def evenMomentMarksTwice (q : ℕ) (j : Fin (2*q)) : Bool :=
  evenMomentMarks q (Fin.cast (by omega) j)

theorem norm_even_pow_eq_sum_mixedWord_twice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (a : ι→ℂ) :
    ((‖∑i,a i‖^(2*q):ℝ):ℂ)=
      ∑f : Fin (2*q)→ι,mixedWord f (evenMomentMarksTwice q) a := by
  have hh (r : ℕ) (hr : r=q+q) :
      ((‖∑i,a i‖^r:ℝ):ℂ)=∑f : Fin r→ι,
        mixedWord f (fun j=>evenMomentMarks q (Fin.cast hr j)) a := by
    subst r
    simpa only [Fin.cast_refl] using norm_even_pow_eq_sum_mixedWord q a
  exact hh (2*q) (by omega)

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The centered contribution of one closed walk. -/
def centeredTraceWalk {N n : ℕ} (c : Fin n→Fin k) (w : Fin (n+1)→Fin N) (ω : Ω) : ℂ :=
  if w 0=w (Fin.last n) then
    coloredWalkWeight (fun j=>W.X N (c j) ω) w-
      ∫x,coloredWalkWeight (fun j=>W.X N (c j) x) w ∂μ else 0

 theorem centered_trace_eq_walk_sum {N n : ℕ} (c : Fin n→Fin k) (ω : Ω) :
    Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω))-
      ∫x,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) x)) ∂μ=
        ∑w : Fin (n+1)→Fin N,W.centeredTraceWalk c w ω := by
  classical
  rw [matrixWordProduct_trace_eq_walk_sum,W.integral_coloredTrace_eq_walk_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : w 0=w (Fin.last n) <;> simp [centeredTraceWalk,coloredTraceWalkIntegral,h]

/-- A walk-family term vanishes if a constituent walk is not closed; otherwise
it is exactly the centered independent-entry product with the correct marks. -/
theorem mixedWord_centeredTraceWalk {N n r : ℕ} (c : Fin n→Fin k)
    (w : Fin r→Fin (n+1)→Fin N) (δ : Fin r→Bool) (ω : Ω) :
    mixedWord w δ (fun u=>W.centeredTraceWalk c u ω)=
      if ∀a,w a 0=w a (Fin.last n) then W.centeredColoredWalkProduct c w δ ω else 0 := by
  classical
  by_cases hc : ∀a,w a 0=w a (Fin.last n)
  · rw [if_pos hc]
    unfold mixedWord
    simp only [centeredTraceWalk,hc,↓reduceIte]
    simp_rw [W.coloredWalkWeight_eq_mixedWord]
    apply Finset.prod_congr rfl
    intro a _
    exact conjugateChoice_centered_mixedWord (δ a) (coloredWalkEntryLabel c (w a))
      (walkEntryConjugation (w a))
      (fun i : EntryIndex k N=>fun ω=>W.X N i.1 ω i.2.val.1 i.2.val.2) ω
  · simp only [hc,forall_const,↓reduceIte]
    push_neg at hc
    obtain ⟨a,ha⟩ := hc
    unfold mixedWord
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [centeredTraceWalk,ha,conjugateChoice]

/-- Exact even absolute moment before taking expectation. -/
theorem centered_trace_even_pow_eq_walk_sum {N n : ℕ}
    (c : Fin n→Fin k) (q : ℕ) (ω : Ω) :
    ((‖Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω))-
      ∫x,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) x)) ∂μ‖^(2*q):ℝ):ℂ)=
      ∑w : Fin (2*q)→Fin (n+1)→Fin N,
        if ∀a,w a 0=w a (Fin.last n) then
          W.centeredColoredWalkProduct c w (evenMomentMarksTwice q) ω else 0 := by
  classical
  rw [W.centered_trace_eq_walk_sum,norm_even_pow_eq_sum_mixedWord_twice]
  simp_rw [W.mixedWord_centeredTraceWalk]

 theorem centered_trace_even_pow_integrable {N n : ℕ} (c : Fin n→Fin k) (q : ℕ) :
    Integrable (fun ω=>‖Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω))-
      ∫x,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) x)) ∂μ‖^(2*q)) μ := by
  classical
  have hi (w : Fin (2*q)→Fin (n+1)→Fin N) :
      Integrable (fun ω=>if ∀a,w a 0=w a (Fin.last n) then
        W.centeredColoredWalkProduct c w (evenMomentMarksTwice q) ω else 0) μ := by
    split_ifs
    · exact W.centeredColoredWalkProduct_integrable c w _
    · exact integrable_zero _ _ _
  have hh := integrable_finset_sum Finset.univ (fun w _=>hi w)
  simp_rw [←W.centered_trace_even_pow_eq_walk_sum] at hh
  simpa only [Complex.ofReal_re] using hh.re

end WignerInput
end PolynomialWigner
