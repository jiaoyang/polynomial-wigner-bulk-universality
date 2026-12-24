import PolynomialWigner.FluctuationIntegrability
import PolynomialWigner.FluctuationExpansionBounds

/-! Genuine singleton gain for joint moments of centered principal inverse
resolvents, derived from individual word moments and exact row cancellation. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner.FluctuationWord
variable {k d N : ℕ}
set_option maxHeartbeats 800000

theorem length_le_bundleLength_of_mem (fs : List (Factor (Fin (N+1))))
    (f : Factor (Fin (N+1))) (hf : f∈fs) : f.word.length≤bundleLength fs :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨f,hf,rfl⟩)

/-- Every singleton label contributes an extra small factor to the actual
joint moment. The only quantitative inputs are individual centered-word
moments; no joint cancellation bound is assumed. -/
theorem actual_initial_joint_moment_singleton_gain
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) {p : NCPolynomial k} (hP : P.Realizes p)
    (z : ℂ) (hz : z.im≠0) (φ : InternalMatrix d →+ ℂ)
    (hraw : ∀f : Factor (Fin (N+1)),f.Valid →
      AllNormMoments (Measure.pi ν) (rawFactor P z φ f))
    {n : ℕ} (hn : 0<n) (f : Fin n → Fin (N+1)) (ε : Fin n → Bool)
    (B ψ : ℝ) (hB : 0<B) (hψ : 0<ψ) (hψ₁ : ψ≤1)
    (hfactor : ∀(U : Finset (Fin (N+1))) (g : Factor (Fin (N+1))),U.card≤n →
      (∀b∈g.word,b.Valid ∧ b.Supported U g.root) → PrimitiveAtZero g →
      g.word.length≤5*n →
      (∫x,‖centeredFactor ν P z φ g x‖^n ∂Measure.pi ν)≤(B*ψ^g.degree)^n) :
    ‖bundleExpectation ν P z φ (initialBundle f ε)‖≤
      ((5*n+1:ℝ)^n*B^n)*ψ^(n+(singletonLabels f).card) := by
  apply norm_initial_expectation_singleton_gain (bundleExpectation ν P z φ)
    (bundleExpectation_singleton_expansion_of_raw_moments ν P hP z hz φ hraw)
    f ε ψ (B^n) hψ.le hψ₁ (pow_nonneg hB.le _)
  intro U gs hU hgs hprim hroots hlen
  have hn' : gs.length=n := by
    have h := congrArg List.length hroots
    simpa only [List.length_map,initialBundle_length] using h
  have hc (g) (hg : g∈gs) := centeredFactor_allNormMoments ν P z φ g
    (hraw g (fun b hb=>(hgs g hg b hb).1))
  have h := bundleExpectation_bound_of_factor_moments ν P z φ gs (by omega)
    B ψ hB hψ (fun g hg=>(hc g hg).1.aestronglyMeasurable)
    (fun g hg=>(hc g hg).2 _ (by omega)) (by
      intro g hg
      rw [hn']
      exact hfactor U g hU (hgs g hg) (hprim g hg)
        ((length_le_bundleLength_of_mem gs g hg).trans hlen))
  simpa only [hn'] using h

end PolynomialWigner.FluctuationWord
