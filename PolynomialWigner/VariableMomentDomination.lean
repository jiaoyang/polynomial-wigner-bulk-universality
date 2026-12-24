import PolynomialWigner.VariableScaledMomentEvent

/-! The actual Proposition 3.4 moment bootstrap, including Markov's inequality. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- Original resolvent events at arbitrarily small losses imply stochastic
domination of the actual finite trace energy. The cumulant identity,
quantitative Taylor remainder, cut allocation, source calculation, all
moments, Young absorption, and Markov argument are proved in the dependency
chain; no moment inequality or bound on a formal channel is an assumption. -/
theorem actualTraceSize_stochasticallyDominated_of_variable_scaled_events {d n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : ℕ → Fin n → TwoResolventTraceData d) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hevents : ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1/3 →
      Nonempty (VariableScaledMomentEvent W P T m δ C₀)) :
    StochasticallyDominated μ
      (fun N ω => regularTraceSize (fun i => (T N i).matrixValue P (fun r => W.X N r ω)))
      (fun _ => 1) := by
  obtain ⟨H₀⟩ := hevents 0 (1/6) (by norm_num) (by norm_num)
  have hrough (N) (i : Fin n) (b : Bool) : NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then (T N i).zt else (T N i).zs) (hermitianMatricesFromEntries z))⁻¹) := by
    by_cases hN : 0 < N
    · exact H₀.event.rough_polynomial N hN i b
    · have hz : N=0 := by omega
      subst N
      exact normPolynomialBound_of_entry_bound _ 0 0 (by norm_num)
        (fun _ a _ => Fin.elim0 a.2)
  have hi (N) (q : ℝ) (hq : 0 ≤ q) :
      Integrable (fun ω => regularTraceSize (fun i => (T N i).matrixValue P (fun r => W.X N r ω))^q) μ :=
    W.integrable_actualTraceSize_rpow P p hP (T N) (hrough N) q hq
  apply stochasticallyDominated_of_high_moment_inequality _ (fun N ω => one_le_regularTraceSize _)
  · intro N q hq
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    refine ⟨?_,hi N _ ?_,hi N _ ?_⟩
    · simpa only [Real.rpow_natCast] using hi N (2*q : ℕ) (Nat.cast_nonneg _)
    · push_cast; linarith
    · push_cast; linarith
  · intro q hq ε hε
    let δ := min (ε/2) (1/6)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδsmall : δ < 1/3 := (min_le_right _ _).trans_lt (by norm_num)
    have hloss : 2*δ ≤ ε := by have := min_le_left (ε/2) (1/6); dsimp [δ]; linarith
    obtain ⟨H⟩ := hevents (q-1) δ hδ hδsmall
    obtain ⟨C,hC,hh⟩ := H.high_moment_inequality p hP hδ hδsmall hC₀ ε hloss
    refine ⟨C,hC,?_⟩
    have he : 2*(q-1)+2=2*q := by omega
    have h₁ : ((2*q : ℕ) : ℝ)-1 = ((2*(q-1)+1 : ℕ) : ℝ) := by
      rw [←he]
      push_cast
      ring
    have h₂ : ((2*q : ℕ) : ℝ)-1/2 = ((2*(q-1)+1 : ℕ) : ℝ)+(1/2 : ℝ) := by
      rw [←he]
      push_cast
      ring
    filter_upwards [hh] with N hN
    simpa only [VariableActualMomentEvent.energy,h₁,h₂,he,Real.rpow_natCast] using hN

end WignerInput
end PolynomialWigner
