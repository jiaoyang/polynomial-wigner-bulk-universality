import PolynomialWigner.ActualTestJetBounds

/-! Derivative constants depend on the test shape, not its jets or dimension. -/
noncomputable section
namespace PolynomialWigner

/-- Genuine mixed derivative jets are uniquely determined by their original function. -/
theorem BivariateSmoothJet.value_eq_of_zero_eq (F G : BivariateSmoothJet)
    (h : ∀ x y, F.value (0,0) x y = G.value (0,0) x y) (q : ℕ × ℕ) (x y : ℝ) :
    F.value q x y = G.value q x y := by
  have hy (x y) : F.value (0,q.2) x y = G.value (0,q.2) x y := by
    have hh := congrArg (fun f : ℝ → ℂ => iteratedDeriv q.2 f y) (funext (h x))
    simpa only [F.iterated_y,G.iterated_y,Nat.zero_add] using hh
  have hh := congrArg (fun f : ℝ → ℂ => iteratedDeriv q.1 f x) (funext (fun t => hy t y))
  simpa only [F.iterated_x,G.iterated_x,Nat.zero_add,Prod.mk.eta] using hh

namespace SmoothTestExpression

/-- A placeholder jet used solely to express dimension-independent numerical budgets. -/
def zeroJet : BivariateSmoothJet where
  value _ _ _ := 0
  deriv_x _ x _ := hasDerivAt_const x 0
  deriv_y _ _ y := hasDerivAt_const y 0

/-- Remove atom identities while retaining every derivative index and operation. -/
def eraseJets : SmoothTestExpression → SmoothTestExpression
  | .constant c => .constant c
  | .atom _ p => .atom zeroJet p
  | .add e f => .add (eraseJets e) (eraseJets f)
  | .mul e f => .mul (eraseJets e) (eraseJets f)
  | .conjugate e => .conjugate (eraseJets e)

theorem eraseJets_differentiate (b : Bool) (e : SmoothTestExpression) :
    eraseJets (differentiate b e) = differentiate b (eraseJets e) := by
  induction e <;> simp_all [eraseJets,differentiate]

theorem eraseJets_iterate (b : Bool) (e : SmoothTestExpression) (m : ℕ) :
    eraseJets ((differentiate b)^[m] e) = (differentiate b)^[m] (eraseJets e) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',eraseJets_differentiate,ih,Function.iterate_succ_apply']

theorem eraseJets_mixedDerivative (e : SmoothTestExpression) (q : ℕ × ℕ) :
    eraseJets (mixedDerivative e q) = mixedDerivative (eraseJets e) q := by
  simp only [mixedDerivative,eraseJets_iterate]

theorem jetBoundConstant_eraseJets (C : (ℕ × ℕ) → ℝ) (e : SmoothTestExpression) :
    jetBoundConstant (fun _ => C) (eraseJets e) = jetBoundConstant (fun _ => C) e := by
  induction e <;> simp_all [eraseJets,jetBoundConstant]

theorem eraseJets_power (e : SmoothTestExpression) (m : ℕ) :
    eraseJets (power e m) = power (eraseJets e) m := by
  induction m <;> simp_all [power,eraseJets]

theorem eraseJets_sum (l : List SmoothTestExpression) :
    eraseJets (sum l) = sum (l.map eraseJets) := by
  induction l <;> simp_all [sum,eraseJets]

theorem eraseJets_highMomentTest (F : BivariateSmoothJet) (l : List BivariateSmoothJet) (m : ℕ) :
    eraseJets (highMomentTest F l m) = highMomentTest zeroJet (List.replicate l.length zeroJet) m := by
  simp only [highMomentTest,eraseJets,eraseJets_power,eraseJets_sum,List.map_map]
  simp [eraseJets,Function.comp_def]

/-- Numerical shape of a coefficient times a high-moment test. -/
def momentTemplate (n m : ℕ) : SmoothTestExpression :=
  .mul (.atom zeroJet (0,0)) (highMomentTest zeroJet (List.replicate n zeroJet) m)

/-- All actual jet identities disappear from the derivative budget. Only
moment order, number of trace observables, and derivative order remain. -/
theorem moment_jetBoundConstant (C : (ℕ × ℕ) → ℝ) (Phi F : BivariateSmoothJet)
    (l : List BivariateSmoothJet) (m : ℕ) (q : ℕ × ℕ) :
    jetBoundConstant (fun _ => C) (mixedDerivative (.mul (.atom Phi (0,0)) (highMomentTest F l m)) q) =
      jetBoundConstant (fun _ => C) (mixedDerivative (momentTemplate l.length m) q) := by
  rw [← jetBoundConstant_eraseJets,eraseJets_mixedDerivative]
  simp only [eraseJets,eraseJets_highMomentTest,momentTemplate]

theorem moment_derivativeBudget (C : (ℕ × ℕ) → ℝ) (Phi F : BivariateSmoothJet)
    (l : List BivariateSmoothJet) (m L : ℕ) :
    derivativeBudget C (.mul (.atom Phi (0,0)) (highMomentTest F l m)) L =
      derivativeBudget C (momentTemplate l.length m) L := by
  unfold derivativeBudget
  exact Finset.sum_congr rfl (fun q _ => moment_jetBoundConstant C Phi F l m q)

theorem usesJets_power (P : BivariateSmoothJet → Prop) (e : SmoothTestExpression)
    (he : usesJets P e) (m : ℕ) : usesJets P (power e m) := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨ih,he⟩

theorem usesJets_sum (P : BivariateSmoothJet → Prop) (l : List SmoothTestExpression)
    (hl : ∀ e ∈ l, usesJets P e) : usesJets P (sum l) := by
  induction l with
  | nil => trivial
  | cons e l ih => exact ⟨hl e (by simp),ih (fun f hf => hl f (by simp [hf]))⟩

theorem usesJets_highMomentTest (P : BivariateSmoothJet → Prop) (F : BivariateSmoothJet)
    (l : List BivariateSmoothJet) (m : ℕ) (hF : P F) (hl : ∀ G ∈ l, P G) :
    usesJets P (highMomentTest F l m) := by
  unfold highMomentTest
  change P F ∧ _
  refine ⟨hF,?_⟩
  apply usesJets_power
  change True ∧ _
  refine ⟨trivial,?_⟩
  apply usesJets_sum
  intro e he
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp he
  exact ⟨hl G hG,hl G hG⟩

/-- Actual derivatives of the moment test have numerical constants depending
only on the number of observables, the moment order, and derivative order. -/
theorem moment_smoothJet_bound (C : (ℕ × ℕ) → ℝ) (hC : ∀ q, 0 ≤ C q)
    (Phi F : BivariateSmoothJet) (l : List BivariateSmoothJet) (m : ℕ)
    (N x y : ℝ) (hN : 1 ≤ N)
    (hPhi : ∀ q, ‖Phi.value q x y‖ ≤ C q*N)
    (hF : ∀ q, ‖F.value q x y‖ ≤ C q*N)
    (hl : ∀ G ∈ l, ∀ q, ‖G.value q x y‖ ≤ C q*N) (q : ℕ × ℕ) :
    ‖(.mul (.atom Phi (0,0)) (highMomentTest F l m) : SmoothTestExpression).smoothJet.value q x y‖ ≤
      jetBoundConstant (fun _ => C) (mixedDerivative (momentTemplate l.length m) q) * N^(2*m+2) := by
  let P := fun G : BivariateSmoothJet => ∀ q, ‖G.value q x y‖ ≤ C q*N
  have he : usesJets P (.mul (.atom Phi (0,0)) (highMomentTest F l m)) :=
    ⟨hPhi,usesJets_highMomentTest P F l m hF hl⟩
  have hb := smoothJet_order_independent_bound _ P (fun _ => C) N x y hN
    (fun _ _ => hC) he (fun G hG => hG) q
  apply hb.trans
  rw [moment_jetBoundConstant]
  apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (phi_highMoment_traceDegree Phi F l m))
  apply jetBoundConstant_nonneg (fun _ => C) (fun _ => True) (fun _ _ => hC)
  induction (mixedDerivative (momentTemplate l.length m) q) <;> simp_all [usesJets]

end SmoothTestExpression
end PolynomialWigner
