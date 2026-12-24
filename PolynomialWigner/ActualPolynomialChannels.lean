import PolynomialWigner.ActualMomentMonomials
import PolynomialWigner.JetPolynomialAtoms
import PolynomialWigner.PolynomialCumulantChannels
import PolynomialWigner.ActualCoefficientSquareSums

/-! Actual differentiated observables inherit the finite cut-channel allocation. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Canonical coefficient derivative at the original full entry tuple. -/
def actualCoefficientDerivative {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) (v : EntryIndex k N × Bool) : ℂ :=
  entryJetObservable v.1 (fun y => P.physicalCoefficientJet p hP T.zs T.zt T.hs T.ht v.1 v.2 y T.Ba φ) q z

/-- Canonical scalar trace derivative at the original full entry tuple. -/
def actualTraceDerivative {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (S : TwoResolventTraceData d)
    (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) (v : EntryIndex k N × Bool) : ℂ :=
  entryJetObservable v.1 (fun y => S.jet P p hP v.1 y) q z

/-- The full actual entry derivative channel follows from individual
coefficient and scalar-trace cuts. The product and derivative allocations
are proved by the finite Leibniz expansion, not supplied as hypotheses. -/
theorem actual_entry_derivative_channel_bound {k d N : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d)) (m : ℕ)
    (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ) (z : EntryIndex k N → ℂ)
    (κ : EntryIndex k N × Bool → ℂ) (n η Z C : ℝ)
    (hq : 2 ≤ q.1+q.2) (hn : 1 ≤ n) (hη : 0 < η) (hZ : 1 ≤ Z) (hC : 1 ≤ C)
    (hweak : 1 ≤ n^3*η^2) (hκ : ∀ v, ‖κ v‖ ≤ C/n^(q.1+q.2+1))
    (htrace : ∀ S ∈ T::l, ‖S.matrixValue P (hermitianMatricesFromEntries z)‖ ≤ Z)
    (hΦsq : ∀ r : ℕ × ℕ, r.1+r.2 ≤ q.1+q.2 →
      (∑ v, ‖actualCoefficientDerivative P p hP T φ r z v‖^2) ≤
        (C*Real.sqrt Z/η*initialSquareGain n (r.1+r.2=0))^2)
    (hΦmax : ∀ r : ℕ × ℕ, r.1+r.2 ≤ q.1+q.2 → ∀ v,
      ‖actualCoefficientDerivative P p hP T φ r z v‖ ≤ C/(n^2*η))
    (hTsq : ∀ S ∈ T::l, ∀ r : ℕ × ℕ, r.1+r.2 ≤ q.1+q.2 → 0 < r.1+r.2 →
      (∑ v, ‖actualTraceDerivative P p hP S r z v‖^2) ≤
        (C*Real.sqrt Z/η^2*initialSquareGain n (r.1+r.2=1))^2)
    (hTmax : ∀ S ∈ T::l, ∀ r : ℕ × ℕ, r.1+r.2 ≤ q.1+q.2 → 0 < r.1+r.2 → ∀ v,
      ‖actualTraceDerivative P p hP S r z v‖ ≤ C/(n^2*η^2))
    (hNoFactor : ∀ r : ℕ × ℕ, r.1+r.2=q.1+q.2 →
      ‖∑ v, κ v*actualCoefficientDerivative P p hP T φ r z v‖ ≤
        C^2*Real.sqrt Z/(n^2*η*Real.sqrt η)) :
    ‖∑ v, κ v*actualEntryMomentDerivative P p hP T l m (normalizedPhysicalTraceFunctional N φ) v q z‖ ≤
      (((2*m+2 : ℕ) : ℝ)^(q.1+q.2)*(1+(l.length : ℝ))^m)*C^(2*m+4)*
        (Real.sqrt Z*Z^(2*m+1)/(n^2*η*Real.sqrt η)+Z^(2*m+1)/(n^4*η^3)) := by
  classical
  let F : JetFactor (Option (TwoResolventTraceData d)) → EntryIndex k N × Bool → ℂ :=
    fun f v => f.eval (actualMomentAtomJet P p hP T (normalizedPhysicalTraceFunctional N φ) v (fun j => z j))
      (z v.1).re (z v.1).im
  let base : JetFactor (Option (TwoResolventTraceData d)) → ℂ := fun f =>
    match f.label with
    | none => 0
    | some S => if f.conjugated then star (S.matrixValue P (hermitianMatricesFromEntries z))
        else S.matrixValue P (hermitianMatricesFromEntries z)
  have heq : (∑ v, κ v*actualEntryMomentDerivative P p hP T l m (normalizedPhysicalTraceFunctional N φ) v q z) =
      ∑ v, κ v*((JetPolynomial.mixed (JetPolynomial.coefficientMoment T l m) q).map
        (fun t => t.1*(t.2.map (fun f => F f v)).prod)).sum := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [actualEntryMomentDerivative_eq_monomials]
    rfl
  rw [heq]
  have horder (t) (ht : t ∈ JetPolynomial.mixed (JetPolynomial.coefficientMoment T l m) q)
      (f) (hf : f ∈ t.2) : f.totalOrder ≤ q.1+q.2 := by
    have ha := (JetPolynomial.coefficientMoment_mixed_allocation T l m q t ht).1
    exact (JetMonomial.totalOrder_le_order hf).trans_eq ha
  have hΦ (f) (hl : f.label = none) (v) : ‖F f v‖ = ‖actualCoefficientDerivative P p hP T φ f.order z v‖ := by
    dsimp only [F,JetFactor.eval]
    rw [hl]
    cases f.conjugated <;> simp only [Bool.false_eq_true,if_false,if_true,norm_star]
    all_goals rfl
  have hT (f) (S) (hl : f.label = some S) (v) : ‖F f v‖ = ‖actualTraceDerivative P p hP S f.order z v‖ := by
    dsimp only [F,JetFactor.eval]
    rw [hl]
    cases f.conjugated <;> simp only [Bool.false_eq_true,if_false,if_true,norm_star]
    all_goals rfl
  apply JetPolynomial.coefficientMoment_channel_bound T l m q F base κ n η Z C hq hn hη hZ hC hweak hκ
  · intro t ht f hf hl ho v
    obtain ⟨S,hS⟩ := Option.ne_none_iff_exists'.mp hl
    have ho' : f.order = (0,0) := by apply Prod.ext <;> dsimp [JetFactor.totalOrder] at ho ⊢ <;> omega
    dsimp only [F,JetFactor.eval,base]
    rw [hS,ho',actualMomentAtomJet_trace_zero]
  · intro t ht f hf hl ho
    obtain ⟨S,hS⟩ := Option.ne_none_iff_exists'.mp hl
    have hS' := JetPolynomial.coefficientMoment_mixed_trace_label T l m q t ht f hf S hS
    dsimp only [base]
    rw [hS]
    cases f.conjugated <;> simpa only [Bool.false_eq_true,if_false,if_true,norm_star] using htrace S hS'
  · intro t ht f hf hl
    simp only [hΦ f hl]
    exact hΦsq f.order (horder t ht f hf)
  · intro t ht f hf hl v
    rw [hΦ f hl]
    exact hΦmax f.order (horder t ht f hf) v
  · intro t ht f hf hl ho
    obtain ⟨S,hS⟩ := Option.ne_none_iff_exists'.mp hl
    have hS' := JetPolynomial.coefficientMoment_mixed_trace_label T l m q t ht f hf S hS
    simp only [hT f S hS]
    exact hTsq S hS' f.order (horder t ht f hf) ho
  · intro t ht f hf hl ho v
    obtain ⟨S,hS⟩ := Option.ne_none_iff_exists'.mp hl
    have hS' := JetPolynomial.coefficientMoment_mixed_trace_label T l m q t ht f hf S hS
    rw [hT f S hS]
    exact hTmax S hS' f.order (horder t ht f hf) ho v
  · intro t ht f hf hl ho
    have hc := JetPolynomial.coefficientMoment_mixed_coefficient_unconjugated T l m q t ht f hf hl
    have hh : ∀ v, F f v = actualCoefficientDerivative P p hP T φ f.order z v := by
      intro v
      dsimp only [F,JetFactor.eval]
      rw [hl,hc]
      rfl
    simp only [hh]
    exact hNoFactor f.order ho

end PolynomialWigner
