import PolynomialWigner.ResolventJetBounds

/-! Polynomial high-moment tests preserve an order-independent growth exponent. -/
noncomputable section
namespace PolynomialWigner
namespace SmoothTestExpression

/-- Which certified scalar jets an expression uses, independent of the order
of the derivatives applied to those jets. -/
def usesJets (P : BivariateSmoothJet → Prop) : SmoothTestExpression → Prop
  | .constant _ => True
  | .atom F _ => P F
  | .add e f => usesJets P e ∧ usesJets P f
  | .mul e f => usesJets P e ∧ usesJets P f
  | .conjugate e => usesJets P e

/-- Polynomial degree in trace observables, unaffected by derivative order. -/
def traceDegree : SmoothTestExpression → ℕ
  | .constant _ => 0
  | .atom _ _ => 1
  | .add e f => max (traceDegree e) (traceDegree f)
  | .mul e f => traceDegree e + traceDegree f
  | .conjugate e => traceDegree e

theorem usesJets_differentiate (P : BivariateSmoothJet → Prop) (b : Bool)
    (e : SmoothTestExpression) (h : usesJets P e) : usesJets P (differentiate b e) := by
  induction e with
  | constant c => trivial
  | atom F p => exact h
  | add e f he hf => exact ⟨he h.1,hf h.2⟩
  | mul e f he hf => exact ⟨⟨he h.1,h.2⟩,⟨h.1,hf h.2⟩⟩
  | conjugate e he => exact he h

theorem traceDegree_differentiate (b : Bool) (e : SmoothTestExpression) :
    traceDegree (differentiate b e) ≤ traceDegree e := by
  induction e with
  | constant c => exact le_rfl
  | atom F p => exact le_rfl
  | add e f he hf => exact max_le_max he hf
  | mul e f he hf => exact max_le (Nat.add_le_add_right he _) (Nat.add_le_add_left hf _)
  | conjugate e he => exact he

theorem usesJets_iterate (P : BivariateSmoothJet → Prop) (b : Bool)
    (e : SmoothTestExpression) (h : usesJets P e) (m : ℕ) :
    usesJets P ((differentiate b)^[m] e) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact usesJets_differentiate P b _ ih

theorem traceDegree_iterate (b : Bool) (e : SmoothTestExpression) (m : ℕ) :
    traceDegree ((differentiate b)^[m] e) ≤ traceDegree e := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (traceDegree_differentiate b _).trans ih

/-- The finite derivative constant obtained by the ordinary product rule. -/
def jetBoundConstant (C : BivariateSmoothJet → (ℕ × ℕ) → ℝ) : SmoothTestExpression → ℝ
  | .constant c => ‖c‖
  | .atom F p => C F p
  | .add e f => jetBoundConstant C e + jetBoundConstant C f
  | .mul e f => jetBoundConstant C e * jetBoundConstant C f
  | .conjugate e => jetBoundConstant C e

theorem jetBoundConstant_nonneg (C : BivariateSmoothJet → (ℕ × ℕ) → ℝ)
    (P : BivariateSmoothJet → Prop) (hC : ∀ F, P F → ∀ p, 0 ≤ C F p)
    (e : SmoothTestExpression) (he : usesJets P e) : 0 ≤ jetBoundConstant C e := by
  induction e with
  | constant c => exact norm_nonneg _
  | atom F p => exact hC F he p
  | add e f he' hf' => exact add_nonneg (he' he.1) (hf' he.2)
  | mul e f he' hf' => exact mul_nonneg (he' he.1) (hf' he.2)
  | conjugate e he' => exact he' he

/-- A polynomial in finitely many trace jets inherits one dimension power
per factor. Differentiation does not change that exponent. -/
theorem norm_eval_le_traceDegree (e : SmoothTestExpression) (P : BivariateSmoothJet → Prop)
    (C : BivariateSmoothJet → (ℕ × ℕ) → ℝ) (N x y : ℝ) (hN : 1 ≤ N)
    (hC : ∀ F, P F → ∀ p, 0 ≤ C F p) (he : usesJets P e)
    (hF : ∀ F, P F → ∀ p, ‖F.value p x y‖ ≤ C F p*N) :
    ‖eval x y e‖ ≤ jetBoundConstant C e*N^traceDegree e := by
  induction e with
  | constant c => simp [eval,jetBoundConstant,traceDegree]
  | atom F p => simpa [eval,jetBoundConstant,traceDegree] using hF F he p
  | add e f he' hf' =>
    apply (norm_add_le _ _).trans
    apply (add_le_add (he' he.1) (hf' he.2)).trans
    simp only [jetBoundConstant,traceDegree,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (le_max_left _ _))
        (jetBoundConstant_nonneg C P hC e he.1))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (le_max_right _ _))
        (jetBoundConstant_nonneg C P hC f he.2))
  | mul e f he' hf' =>
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul (he' he.1) (hf' he.2) (norm_nonneg _)
      (mul_nonneg (jetBoundConstant_nonneg C P hC e he.1) (pow_nonneg (zero_le_one.trans hN) _))).trans_eq
    simp only [jetBoundConstant,traceDegree,pow_add]
    ring
  | conjugate e he' => simpa only [eval,jetBoundConstant,traceDegree,norm_star] using he' he

/-- All mixed derivatives of the actual polynomial test jet have the same
dimension exponent as the undifferentiated polynomial. -/
theorem smoothJet_order_independent_bound (e : SmoothTestExpression)
    (P : BivariateSmoothJet → Prop) (C : BivariateSmoothJet → (ℕ × ℕ) → ℝ)
    (N x y : ℝ) (hN : 1 ≤ N) (hC : ∀ F, P F → ∀ p, 0 ≤ C F p)
    (he : usesJets P e) (hF : ∀ F, P F → ∀ p, ‖F.value p x y‖ ≤ C F p*N)
    (p : ℕ × ℕ) :
    ‖e.smoothJet.value p x y‖ ≤ jetBoundConstant C (mixedDerivative e p)*N^traceDegree e := by
  have hu : usesJets P (mixedDerivative e p) :=
    usesJets_iterate P false _ (usesJets_iterate P true e he p.2) p.1
  have hd : traceDegree (mixedDerivative e p) ≤ traceDegree e :=
    (traceDegree_iterate false _ _).trans (traceDegree_iterate true _ _)
  apply (norm_eval_le_traceDegree (mixedDerivative e p) P C N x y hN hC hu hF).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hd)
    (jetBoundConstant_nonneg C P hC _ hu)

theorem traceDegree_power (e : SmoothTestExpression) (q : ℕ) :
    traceDegree (power e q) = q*traceDegree e := by
  induction q with
  | zero => simp [power,traceDegree]
  | succ q ih => simp only [power,traceDegree,ih,Nat.succ_mul]

theorem traceDegree_sum_le (l : List SmoothTestExpression) (d : ℕ)
    (hl : ∀ e ∈ l, traceDegree e ≤ d) : traceDegree (sum l) ≤ d := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    exact max_le (hl e (List.mem_cons_self))
      (ih (fun f hf => hl f (List.mem_cons_of_mem _ hf)))

/-- The product `Phi * conj(t_a) * (1+sum |t_b|²)^q` has at most `2q+2`
trace factors. This number, rather than the derivative order, controls its
dimension-growth exponent in the Taylor remainder. -/
theorem phi_highMoment_traceDegree (Phi F : BivariateSmoothJet)
    (l : List BivariateSmoothJet) (q : ℕ) :
    traceDegree (.mul (.atom Phi (0,0)) (highMomentTest F l q)) ≤ 2*q+2 := by
  have hs : traceDegree (sum (l.map (fun G =>
      .mul (.atom G (0,0)) (.conjugate (.atom G (0,0)))))) ≤ 2 := by
    apply traceDegree_sum_le
    intro e he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp he
    exact le_rfl
  simp only [highMomentTest,traceDegree,traceDegree_power]
  have hmax : max 0 (traceDegree (sum (l.map (fun G =>
      .mul (.atom G (0,0)) (.conjugate (.atom G (0,0))))))) ≤ 2 := max_le (by omega) hs
  nlinarith

end SmoothTestExpression
end PolynomialWigner
