import PolynomialWigner.MonomialCumulantChannels
import PolynomialWigner.JetPolynomialMass

/-! Finite coefficient-mass assembly of the pointwise cumulant channels. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace JetPolynomial
variable {ι α : Type*} [Fintype α]

/-- Exchange the finite physical sum and the finite Leibniz expansion. -/
theorem sum_eval_exchange (P : JetPolynomial ι) (F : JetFactor ι → α → ℂ) (κ : α → ℂ) :
    (∑ i, κ i*(P.map (fun t => t.1*(t.2.map (fun f => F f i)).prod)).sum) =
      (P.map (fun t => t.1*(∑ i, κ i*(t.2.map (fun f => F f i)).prod))).sum := by
  induction P with
  | nil => simp
  | cons t P ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- The coefficient mass, rather than the number or labels of observables,
controls summing the finitely many pointwise monomial estimates. -/
theorem sum_eval_norm_le_mass (P : JetPolynomial ι) (F : JetFactor ι → α → ℂ) (κ : α → ℂ)
    (H : ℝ) (hterm : ∀ t ∈ P, ‖∑ i, κ i*(t.2.map (fun f => F f i)).prod‖ ≤ H) :
    ‖∑ i, κ i*(P.map (fun t => t.1*(t.2.map (fun f => F f i)).prod)).sum‖ ≤ mass P*H := by
  rw [sum_eval_exchange]
  induction P with
  | nil => simp [mass]
  | cons t P ih =>
    simp only [List.map_cons,List.sum_cons,mass]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hterm t List.mem_cons_self) (norm_nonneg t.1))
      (ih (fun s hs => hterm s (List.mem_cons_of_mem _ hs)))).trans_eq
    simp only [mass]
    ring

/-- The full high-moment derivative channel follows from its individual
cut estimates, with an explicit finite combinatorial constant. -/
theorem coefficientMoment_channel_bound (i : ι) (l : List ι) (m : ℕ) (q : ℕ × ℕ)
    (F : JetFactor (Option ι) → α → ℂ) (base : JetFactor (Option ι) → ℂ) (κ : α → ℂ)
    (n η Z C : ℝ) (hq : 2 ≤ q.1+q.2)
    (hn : 1 ≤ n) (hη : 0 < η) (hZ : 1 ≤ Z) (hC : 1 ≤ C) (hweak : 1 ≤ n^3*η^2)
    (hκ : ∀ a, ‖κ a‖ ≤ C/n^(q.1+q.2+1))
    (hzero : ∀ t ∈ mixed (coefficientMoment i l m) q, ∀ f ∈ t.2,
      f.label ≠ none → f.totalOrder = 0 → ∀ a, F f a = base f)
    (hbase : ∀ t ∈ mixed (coefficientMoment i l m) q, ∀ f ∈ t.2,
      f.label ≠ none → f.totalOrder = 0 → ‖base f‖ ≤ Z)
    (hΦsq : ∀ t ∈ mixed (coefficientMoment i l m) q, ∀ f ∈ t.2, f.label = none →
      (∑ a, ‖F f a‖^2) ≤ (C*Real.sqrt Z/η*initialSquareGain n (f.totalOrder=0))^2)
    (hΦmax : ∀ t ∈ mixed (coefficientMoment i l m) q, ∀ f ∈ t.2, f.label = none →
      ∀ a, ‖F f a‖ ≤ C/(n^2*η))
    (hTsq : ∀ t ∈ mixed (coefficientMoment i l m) q, ∀ f ∈ t.2,
      f.label ≠ none → 0 < f.totalOrder →
      (∑ a, ‖F f a‖^2) ≤ (C*Real.sqrt Z/η^2*initialSquareGain n (f.totalOrder=1))^2)
    (hTmax : ∀ t ∈ mixed (coefficientMoment i l m) q, ∀ f ∈ t.2,
      f.label ≠ none → 0 < f.totalOrder → ∀ a, ‖F f a‖ ≤ C/(n^2*η^2))
    (hNoFactor : ∀ t ∈ mixed (coefficientMoment i l m) q, ∀ f ∈ t.2,
      f.label = none → f.totalOrder = q.1+q.2 →
      ‖∑ a, κ a*F f a‖ ≤ C^2*Real.sqrt Z/(n^2*η*Real.sqrt η)) :
    ‖∑ a, κ a*((mixed (coefficientMoment i l m) q).map
      (fun t => t.1*(t.2.map (fun f => F f a)).prod)).sum‖ ≤
      (((2*m+2 : ℕ) : ℝ)^(q.1+q.2)*(1+(l.length : ℝ))^m)*C^(2*m+4)*
        (Real.sqrt Z*Z^(2*m+1)/(n^2*η*Real.sqrt η)+Z^(2*m+1)/(n^4*η^3)) := by
  let H := C^(2*m+4)*(Real.sqrt Z*Z^(2*m+1)/(n^2*η*Real.sqrt η)+Z^(2*m+1)/(n^4*η^3))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  apply (sum_eval_norm_le_mass _ F κ H ?_).trans
  · apply (mul_le_mul_of_nonneg_right (mass_mixed_coefficientMoment_le i l m q) hH).trans_eq
    dsimp only [H]
    ring
  · intro t ht
    obtain ⟨ho,hl,hc⟩ := coefficientMoment_mixed_allocation i l m q t ht
    have hh := monomial_cumulant_channel_bound t.2 F base κ (2*m+2) (q.1+q.2) n η Z C
      hc hl ho hq hn hη hZ hC hweak hκ (hzero t ht) (hbase t ht) (hΦsq t ht)
      (hΦmax t ht) (hTsq t ht) (hTmax t ht) (hNoFactor t ht)
    simpa only [show 2*m+2+2=2*m+4 by omega,show 2*m+2-1=2*m+1 by omega] using hh

end JetPolynomial
end PolynomialWigner
