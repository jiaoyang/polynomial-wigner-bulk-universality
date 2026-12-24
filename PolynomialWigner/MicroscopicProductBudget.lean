import PolynomialWigner.MicroscopicProductJets
import PolynomialWigner.StochasticClosure

/-! Finite product-rule budgets are stochastically bounded whenever the
original one-resolvent entry budget is stochastically bounded. -/
noncomputable section
namespace PolynomialWigner
open MeasureTheory

namespace JetMonomial

theorem cost_stochasticallyDominated {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : ι → (ℕ×ℕ) → ℕ → Ω → ℝ)
    (hC : ∀ i q,StochasticallyDominated μ (C i q) (fun _=>1)) (l : JetMonomial ι) :
    StochasticallyDominated μ (fun N ω=>cost (fun i q=>C i q N ω) l) (fun _=>1) := by
  induction l with
  | nil => exact stochasticallyDominated_const 1
  | cons a l ih =>
    simpa only [cost,List.map_cons,List.prod_cons,one_mul] using (hC a.label a.order).mul ih
end JetMonomial
namespace JetPolynomial

theorem cost_stochasticallyDominated {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : ι → (ℕ×ℕ) → ℕ → Ω → ℝ)
    (hC : ∀ i q,StochasticallyDominated μ (C i q) (fun _=>1)) (P : JetPolynomial ι) :
    StochasticallyDominated μ (fun N ω=>cost (fun i q=>C i q N ω) P) (fun _=>1) := by
  induction P with
  | nil => exact stochasticallyDominated_const 0
  | cons t P ih =>
    exact ((JetMonomial.cost_stochasticallyDominated C hC t.2).const_mul ‖t.1‖).add_one_scale ih
end JetPolynomial

theorem singleProductDerivativeBudget_stochasticallyDominated
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ → Ω → ℝ} (hM : StochasticallyDominated μ M (fun _=>1))
    (d : ℕ) (l : List ι) (q : ℕ×ℕ) (K B : ℝ) :
    StochasticallyDominated μ (fun N ω=>singleProductDerivativeBudget d l q (M N ω) K B) (fun _=>1) := by
  apply JetPolynomial.cost_stochasticallyDominated
  intro i r
  have hw := SupportedResolventWord.boundConstant_stochasticallyDominated hM
    (((2*(d+1):ℕ):ℝ)^2*(2*K)) (SupportedResolventWord.mixedSingle r)
  cases i with
  | none => exact hw.const_mul _
  | some i => exact (hw.const_mul B).add_one_scale (stochasticallyDominated_const B)

end PolynomialWigner
