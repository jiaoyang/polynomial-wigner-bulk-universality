import PolynomialWigner.IntegratedActualChannels
import PolynomialWigner.ActualWordCumulantChannels

/-! Equation (3.48) for genuine Wigner cumulants from ordinary resolvent words. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem sqrt_mul_nat_power_eq_rpow (Z : ℝ) (hZ : 0 < Z) (m : ℕ) :
    Real.sqrt Z*Z^m = Z^((m : ℝ)+1/2) := by
  rw [Real.rpow_add hZ,Real.rpow_natCast,←Real.sqrt_eq_rpow]
  ring

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The full higher-cumulant expectation estimate (3.48). All entry
cumulants, derivative allocations, square sums, fractional moments, and
exceptional integrals are proved. The event hypotheses concern only the
original undifferentiated single, pair, and triple resolvents. -/
theorem actualHigherCumulant_expectation_of_words [IsProbabilityMeasure μ] {d n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : ℕ → Fin n → TwoResolventTraceData d) (i : Fin n) (m L D : ℕ)
    (φ : ℕ → InternalMatrix d →L[ℂ] ℂ)
    (Crough K CB P₀ : ℝ) (r : ℕ)
    (hCrough : 0 ≤ Crough) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hB : ∀ N j, (∑ a, ∑ b, ‖(T N j).Ba a b‖) ≤ CB)
    (hBb : ∀ N j, (∑ a, ∑ b, ‖(T N j).Bb a b‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ a b, ‖U a b‖ ≤ A) →
      ‖physicalWordFunctional (normalizedPhysicalTraceFunctional N (φ N))
        (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ N, 0 < N → ∀ j, ∀ (z : EntryIndex k N → ℂ) (b : Bool) a b',
      ‖((P.evaluate (if b then (T N j).zt else (T N j).zs) (hermitianMatricesFromEntries z))⁻¹) a b'‖ ≤
        Crough*((N : ℝ)*entryNormEnvelope z)^r)
    (η M Q₂ E₂ Q₃ E₃ CG Ccut : ℕ → ℝ)
    (hη : ∀ N, 0 < N → 0 < η N) (hηone : ∀ N, 0 < N → η N ≤ 1)
    (hM : ∀ N, 0 ≤ M N) (hQ₂ : ∀ N, 0 ≤ Q₂ N) (hE₂ : ∀ N, 0 ≤ E₂ N) (hCG : ∀ N, 0 ≤ CG N)
    (hweak : ∀ (N : ℕ), 0 < N → 1 ≤ (Real.sqrt N)^3*(η N)^2)
    (hbudget : ∀ N, ActualCutBudget k d L (M N) K ‖φ N‖ (Q₂ N) (E₂ N) (Q₃ N) (E₃ N) (CG N)
      (Ccut N) W.entryCumulantBudget)
    (G : ℕ → Set Ω) (hG : ∀ N, MeasurableSet (G N))
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal (((N : ℝ)^q)⁻¹))
    (hwords : ∀ N, 0 < N → ∀ ω ∈ G N, ∀ j,
      RegularWordCutBounds P (T N j) (W.entryTuple N ω) (M N) (η N)
        (regularTraceSize (fun j => (T N j).matrixValue P (fun a => W.X N a ω)))
        (Q₂ N) (E₂ N) (Q₃ N) (E₃ N))
    (hGo : ∀ N, 0 < N → ∀ ω ∈ G N, ∀ j, ∀ (s : Bool) a b, a ≠ b →
      ‖P.physicalResolvent (if s then (T N j).zt else (T N j).zs)
        (hermitianMatricesFromEntries (W.entryTuple N ω)) a b‖ ≤ CG N/(Real.sqrt N*Real.sqrt (η N))) :
    ∀ᶠ N in atTop,
      ‖∑ v : EntryIndex k N × Bool, ∑ q ∈ cumulantNonlinearOrders L,
        W.entryCumulantCoefficient N v.1 v.2 q *
          ∫ ω, actualEntryMomentDerivative P p hP (T N i) (List.ofFn (T N)) m
            (normalizedPhysicalTraceFunctional N (φ N)) v q (W.entryTuple N ω) ∂μ‖ ≤
      nonlinearCutConstant m n L (Ccut N)/((N : ℝ)*(η N)*Real.sqrt (η N))*
        (∫ ω, regularTraceSize (fun j => (T N j).matrixValue P (fun a => W.X N a ω))^((2*m+1 : ℕ)+1/2 : ℝ) ∂μ)+
      nonlinearCutConstant m n L (Ccut N)/((N : ℝ)^2*(η N)^3)*
        (∫ ω, regularTraceSize (fun j => (T N j).matrixValue P (fun a => W.X N a ω))^(2*m+1) ∂μ)+
      ((N : ℝ)^D)⁻¹ := by
  let c₁ := fun N => nonlinearCutConstant m n L (Ccut N)/((N : ℝ)*(η N)*Real.sqrt (η N))
  let c₂ := fun N => nonlinearCutConstant m n L (Ccut N)/((N : ℝ)^2*(η N)^3)
  have hC (N) : 0 ≤ nonlinearCutConstant m n L (Ccut N) :=
    nonlinearCutConstant_nonneg m n L (Ccut N) (zero_le_one.trans (hbudget N).one)
  have hc₁ (N) : 0 ≤ c₁ N := by
    by_cases hN : 0 < N
    · have hh := hη N hN
      exact div_nonneg (hC N) (by positivity)
    · have he : N = 0 := by omega
      simp [c₁,he]
  have hc₂ (N) : 0 ≤ c₂ N := by
    by_cases hN : 0 < N
    · have hh := hη N hN
      exact div_nonneg (hC N) (by positivity)
    · have he : N = 0 := by omega
      simp [c₂,he]
  have he := W.actualHigherCumulant_expectation P p hP T i m L D
    (fun N => normalizedPhysicalTraceFunctional N (φ N)) Crough K CB P₀ r
    hCrough hK hCB hP₀ hKentries hB hBb hφ hrough G hG htail c₁ c₂
    ((2*m+1 : ℕ)+1/2 : ℝ) (2*m+1 : ℕ) (by positivity) (by positivity) hc₁ hc₂ (by
      intro N hN ω hω
      let Z := regularTraceSize (fun j => (T N j).matrixValue P (fun a => W.X N a ω))
      have hz : 1 ≤ Z := one_le_regularTraceSize _
      have hn : 1 ≤ Real.sqrt (N : ℝ) := by
        exact Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hN)
      have hmem (S : TwoResolventTraceData d) (hS : S ∈ T N i::List.ofFn (T N)) : ∃ j, S=T N j := by
        rcases List.mem_cons.mp hS with hS | hS
        · exact ⟨i,hS⟩
        · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hS
          exact ⟨j,hj.symm⟩
      have hh := W.actualHigherCumulantTuple_of_word_bounds P p hP (T N i) (List.ofFn (T N)) m
        (φ N) (W.entryTuple N ω) (Real.sqrt N) (η N) Z (M N) K (Q₂ N) (E₂ N) (Q₃ N) (E₃ N)
        (CG N) (Ccut N) hN hn (Real.sq_sqrt (Nat.cast_nonneg N)) (hη N hN) (hηone N hN) hz
        (hM N) hK (hQ₂ N) (hE₂ N) (hCG N) hKs
        (fun S hS => by obtain ⟨j,rfl⟩ := hmem S hS; exact hwords N hN ω hω j)
        (hGo N hN ω hω i)
        (fun S hS => by
          obtain ⟨j,rfl⟩ := hmem S hS
          rw [W.hermitianMatricesFromEntries_entryTuple]
          exact norm_le_regularTraceSize (fun j => (T N j).matrixValue P (fun a => W.X N a ω)) j)
        (hweak N hN) (hbudget N)
      apply hh.trans_eq
      rw [List.length_ofFn,Real.sq_sqrt (Nat.cast_nonneg N),
        show (Real.sqrt (N : ℝ))^4=(N : ℝ)^2 by
          rw [show 4=2*2 by norm_num,pow_mul,Real.sq_sqrt (Nat.cast_nonneg N)],
        sqrt_mul_nat_power_eq_rpow Z (lt_of_lt_of_le zero_lt_one hz)]
      simp only [Real.rpow_natCast,c₁,c₂]
      ring)
  simpa only [Real.rpow_natCast,c₁,c₂] using he

end WignerInput
end PolynomialWigner
