import PolynomialWigner.StochasticClosure

/-! Finite sums and products used by the fixed-length loop hierarchy. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem stochasticallyDominated_finset_prod_unit {ι : Type*}
    (s : Finset ι) (F : ι → ℕ → Ω → ℝ)
    (hF : ∀ i∈s, StochasticallyDominated μ (F i) (fun _ => 1)) :
    StochasticallyDominated μ (fun N ω => ∏ i∈s, F i N ω) (fun _ => 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stochasticallyDominated_const (μ:=μ) 1
  | @insert i s hi ih =>
    have hx := hF i (Finset.mem_insert_self _ _)
    have hy := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi,one_mul] using hx.mul hy

theorem stochasticallyDominated_finset_sum_scale {ι : Type*}
    (s : Finset ι) (F : ι → ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, 0<a N)
    (hF : ∀ i∈s, StochasticallyDominated μ (F i) a) :
    StochasticallyDominated μ (fun N ω => ∑ i∈s, F i N ω) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply stochasticallyDominated_of_bound _ _ ha
    filter_upwards [ha] with N hN
    intro ω
    simpa using hN.le
  | @insert i s hi ih =>
    have hx := hF i (Finset.mem_insert_self _ _)
    have hy := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hx.add_same_scale hy

theorem stochasticallyDominated_complex_finset_prod_unit {ι : Type*}
    (s : Finset ι) (F : ι → ℕ → Ω → ℂ)
    (hF : ∀ i∈s, StochasticallyDominated μ (fun N ω => ‖F i N ω‖) (fun _ => 1)) :
    StochasticallyDominated μ (fun N ω => ‖∏ i∈s, F i N ω‖) (fun _ => 1) := by
  simpa only [norm_prod] using stochasticallyDominated_finset_prod_unit s
    (fun i N ω => ‖F i N ω‖) hF

theorem stochasticallyDominated_complex_finset_sum_scale {ι : Type*}
    (s : Finset ι) (F : ι → ℕ → Ω → ℂ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, 0<a N)
    (hF : ∀ i∈s, StochasticallyDominated μ (fun N ω => ‖F i N ω‖) a) :
    StochasticallyDominated μ (fun N ω => ‖∑ i∈s, F i N ω‖) a := by
  apply (stochasticallyDominated_finset_sum_scale s (fun i N ω => ‖F i N ω‖) a ha hF).mono
    _ (Eventually.of_forall (fun _ => le_rfl))
  apply Eventually.of_forall
  intro N ω
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  exact norm_sum_le _ _

end PolynomialWigner
