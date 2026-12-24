import PolynomialWigner.StochasticFiniteAlgebra

/-! The exact scalar reduction of Lemma 4.8, before expectation.  The three
inputs are the actual quadratic, transpose, and interaction contractions. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner

/-- Scalar expression obtained after the finite cumulant contraction. -/
def scalarLoopExpression {n : ℕ} (β : Beta) (Q T : ℂ)
    (I s : Fin n → ℂ) : ℂ :=
  (Q+((2-β.value)/β.value)*T)*(∏ a,s a)+
    ∑ a,I a*excludedProduct s a

/-- All three approximation errors enter linearly. This identity includes
coincident auxiliary parameters and parameters in different half-planes. -/
theorem scalar_loop_error_identity {N n : ℕ} (β : Beta)
    (x : Fin N → ℝ) (center : ℝ) (w : ℂ) (aux : Fin n → ℂ)
    (c Q T : ℂ) (I : Fin n → ℂ) :
    scalarLoopExpression β Q T I (fun a => microscopicResolvent x center (aux a))-
      c*loopIntegrand β x center w aux =
    ((Q-c*(microscopicResolvent x center w^2+1))+
      ((2-β.value)/β.value)*(T-c*resolventDerivative x w))*
        (∏ a,microscopicResolvent x center (aux a))+
      ∑ a,(I a-c*(2/β.value)*interaction x w (aux a))*
        excludedProduct (fun b => microscopicResolvent x center (aux b)) a := by
  unfold scalarLoopExpression loopIntegrand
  simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,mul_assoc]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem StochasticallyDominated.complex_norm_add
    {A B : ℕ → Ω → ℂ} {a : ℕ → ℝ}
    (hA : StochasticallyDominated μ (fun N ω => ‖A N ω‖) a)
    (hB : StochasticallyDominated μ (fun N ω => ‖B N ω‖) a) :
    StochasticallyDominated μ (fun N ω => ‖A N ω+B N ω‖) a := by
  apply (hA.add_same_scale hB).mono _ (Eventually.of_forall (fun _ => le_rfl))
  apply Eventually.of_forall
  intro N ω
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (by positivity)]
  exact norm_add_le _ _

theorem StochasticallyDominated.complex_norm_const_mul
    {A : ℕ → Ω → ℂ} {a : ℕ → ℝ}
    (hA : StochasticallyDominated μ (fun N ω => ‖A N ω‖) a) (c : ℂ) :
    StochasticallyDominated μ (fun N ω => ‖c*A N ω‖) a := by
  simpa only [norm_mul] using hA.const_mul ‖c‖

/-- Fixed-length products preserve the microscopic contraction error scale.
No microscopic moment estimate is used in this probabilistic step. -/
theorem scalar_loop_error_stochasticallyDominated {n : ℕ} (β : Beta)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (w : ℕ → ℂ) (aux : ℕ → Fin n → ℂ) (c : ℂ)
    (Q T : ℕ → Ω → ℂ) (I : Fin n → ℕ → Ω → ℂ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, 0<a N)
    (hQ : StochasticallyDominated μ (fun N ω =>
      ‖Q N ω-c*(microscopicResolvent (x N ω) center (w N)^2+1)‖) a)
    (hT : StochasticallyDominated μ (fun N ω =>
      ‖T N ω-c*resolventDerivative (x N ω) (w N)‖) a)
    (hI : ∀ j, StochasticallyDominated μ (fun N ω =>
      ‖I j N ω-c*(2/β.value)*interaction (x N ω) (w N) (aux N j)‖) a)
    (hs : ∀ j, StochasticallyDominated μ (fun N ω =>
      ‖microscopicResolvent (x N ω) center (aux N j)‖) (fun _ => 1)) :
    StochasticallyDominated μ (fun N ω =>
      ‖scalarLoopExpression β (Q N ω) (T N ω) (fun j => I j N ω)
        (fun j => microscopicResolvent (x N ω) center (aux N j))-
          c*loopIntegrand β (x N ω) center (w N) (aux N)‖) a := by
  classical
  have hp (s : Finset (Fin n)) :=
    stochasticallyDominated_complex_finset_prod_unit (μ:=μ) s
      (fun j N ω => microscopicResolvent (x N ω) center (aux N j))
      (fun j _ => hs j)
  have hQT := (_root_.PolynomialWigner.StochasticallyDominated.complex_norm_add hQ)
    ((_root_.PolynomialWigner.StochasticallyDominated.complex_norm_const_mul hT) ((2-β.value)/β.value))
  have hQTp : StochasticallyDominated μ (fun N ω =>
      ‖((Q N ω-c*(microscopicResolvent (x N ω) center (w N)^2+1))+
        ((2-β.value)/β.value)*(T N ω-c*resolventDerivative (x N ω) (w N)))*
          ∏ j,microscopicResolvent (x N ω) center (aux N j)‖) a := by
    simpa only [norm_mul,mul_one] using hQT.mul (hp Finset.univ)
  have hIp (j : Fin n) : StochasticallyDominated μ (fun N ω =>
      ‖(I j N ω-c*(2/β.value)*interaction (x N ω) (w N) (aux N j))*
        excludedProduct (fun b => microscopicResolvent (x N ω) center (aux N b)) j‖) a := by
    simpa only [excludedProduct,norm_mul,mul_one] using
      (hI j).mul (hp (Finset.univ.erase j))
  have hIs := stochasticallyDominated_complex_finset_sum_scale (μ:=μ) Finset.univ
    (fun j N ω => (I j N ω-c*(2/β.value)*interaction (x N ω) (w N) (aux N j))*
      excludedProduct (fun b => microscopicResolvent (x N ω) center (aux N b)) j)
    a ha (fun j _ => hIp j)
  simpa only [scalar_loop_error_identity] using (_root_.PolynomialWigner.StochasticallyDominated.complex_norm_add hQTp) hIs

/-- The transpose estimate is needed only with its symmetry-class coefficient. -/
theorem scalar_loop_error_stochasticallyDominated_weighted {n : ℕ} (β : Beta)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (w : ℕ → ℂ) (aux : ℕ → Fin n → ℂ) (c : ℂ)
    (Q T : ℕ → Ω → ℂ) (I : Fin n → ℕ → Ω → ℂ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, 0<a N)
    (hQ : StochasticallyDominated μ (fun N ω =>
      ‖Q N ω-c*(microscopicResolvent (x N ω) center (w N)^2+1)‖) a)
    (hT : StochasticallyDominated μ (fun N ω =>
      ‖((2-β.value)/β.value)*(T N ω-c*resolventDerivative (x N ω) (w N))‖) a)
    (hI : ∀ j, StochasticallyDominated μ (fun N ω =>
      ‖I j N ω-c*(2/β.value)*interaction (x N ω) (w N) (aux N j)‖) a)
    (hs : ∀ j, StochasticallyDominated μ (fun N ω =>
      ‖microscopicResolvent (x N ω) center (aux N j)‖) (fun _ => 1)) :
    StochasticallyDominated μ (fun N ω =>
      ‖scalarLoopExpression β (Q N ω) (T N ω) (fun j => I j N ω)
        (fun j => microscopicResolvent (x N ω) center (aux N j))-
          c*loopIntegrand β (x N ω) center (w N) (aux N)‖) a := by
  classical
  have hp (s : Finset (Fin n)) :=
    stochasticallyDominated_complex_finset_prod_unit (μ:=μ) s
      (fun j N ω => microscopicResolvent (x N ω) center (aux N j))
      (fun j _ => hs j)
  have hQT := (_root_.PolynomialWigner.StochasticallyDominated.complex_norm_add hQ) hT
  have hQTp : StochasticallyDominated μ (fun N ω =>
      ‖((Q N ω-c*(microscopicResolvent (x N ω) center (w N)^2+1))+
        ((2-β.value)/β.value)*(T N ω-c*resolventDerivative (x N ω) (w N)))*
          ∏ j,microscopicResolvent (x N ω) center (aux N j)‖) a := by
    simpa only [norm_mul,mul_one] using hQT.mul (hp Finset.univ)
  have hIp (j : Fin n) : StochasticallyDominated μ (fun N ω =>
      ‖(I j N ω-c*(2/β.value)*interaction (x N ω) (w N) (aux N j))*
        excludedProduct (fun b => microscopicResolvent (x N ω) center (aux N b)) j‖) a := by
    simpa only [excludedProduct,norm_mul,mul_one] using
      (hI j).mul (hp (Finset.univ.erase j))
  have hIs := stochasticallyDominated_complex_finset_sum_scale (μ:=μ) Finset.univ
    (fun j N ω => (I j N ω-c*(2/β.value)*interaction (x N ω) (w N) (aux N j))*
      excludedProduct (fun b => microscopicResolvent (x N ω) center (aux N b)) j)
    a ha (fun j _ => hIp j)
  simpa only [scalar_loop_error_identity] using (_root_.PolynomialWigner.StochasticallyDominated.complex_norm_add hQTp) hIs

/-- The actual transpose contraction is required only in the real symmetry
class; its coefficient vanishes identically in the complex class. -/
theorem scalar_loop_error_stochasticallyDominated_real_transpose {n : ℕ} (β : Beta)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (w : ℕ → ℂ) (aux : ℕ → Fin n → ℂ) (c : ℂ)
    (Q T : ℕ → Ω → ℂ) (I : Fin n → ℕ → Ω → ℂ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, 0<a N)
    (hQ : StochasticallyDominated μ (fun N ω =>
      ‖Q N ω-c*(microscopicResolvent (x N ω) center (w N)^2+1)‖) a)
    (hT : β=.one → StochasticallyDominated μ (fun N ω =>
      ‖T N ω-c*resolventDerivative (x N ω) (w N)‖) a)
    (hI : ∀ j, StochasticallyDominated μ (fun N ω =>
      ‖I j N ω-c*(2/β.value)*interaction (x N ω) (w N) (aux N j)‖) a)
    (hs : ∀ j, StochasticallyDominated μ (fun N ω =>
      ‖microscopicResolvent (x N ω) center (aux N j)‖) (fun _ => 1)) :
    StochasticallyDominated μ (fun N ω =>
      ‖scalarLoopExpression β (Q N ω) (T N ω) (fun j => I j N ω)
        (fun j => microscopicResolvent (x N ω) center (aux N j))-
          c*loopIntegrand β (x N ω) center (w N) (aux N)‖) a := by
  apply scalar_loop_error_stochasticallyDominated_weighted β x center w aux c Q T I a ha hQ
  · cases β with
    | one => simpa only [beta_one_derivative_coefficient,one_mul] using hT rfl
    | two =>
      simp only [beta_two_derivative_coefficient,zero_mul,norm_zero]
      apply stochasticallyDominated_of_bound _ a ha
      filter_upwards [ha] with N hN
      intro ω
      simpa only [abs_zero] using hN.le
  · exact hI
  · exact hs

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  StochasticallyDominated.complex_norm_add
  StochasticallyDominated.complex_norm_const_mul)
end BourgadeHuang
