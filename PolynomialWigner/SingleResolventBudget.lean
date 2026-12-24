import PolynomialWigner.ActualSingleProductJets
import PolynomialWigner.StochasticClosure

/-! A fixed finite collection of actual resolvents has a single measurable
entry budget. This turns single-resolvent domination into the simultaneous
majorant needed by the scalar cumulant expansion. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 800000
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : WignerInput k β Ω μ)

theorem exists_single_resolvent_entry_budget {d : ℕ} {ι : Type*} [Fintype ι]
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (z : ι → ℕ → ℂ) (hz : ∀s N,(z s N).im≠0)
    (hG : ∀s,StochasticallyDominated μ
      (fun N ω=>‖(P.evaluate (z s N) (fun r=>W.X N r ω))⁻¹‖) (fun _=>1)) :
    ∃M : ℕ → Ω → ℝ,(∀N ω,0≤M N ω) ∧ (∀N,Measurable (M N)) ∧
      StochasticallyDominated μ M (fun _=>1) ∧
      ∀N ω s i j,‖((P.evaluate (z s N) (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω := by
  let G := fun s N ω=>(P.evaluate (z s N) (fun r=>W.X N r ω))⁻¹
  let M := fun N ω=>1+∑s,‖G s N ω‖
  have hmeas (s : ι) (N : ℕ) : Measurable (fun ω=>‖G s N ω‖) := by
    have hc := (P.continuous_inverse_evaluate_hermitian (N:=N) p hP (z s N) (hz s N)).norm.measurable
    simpa only [G,Function.comp_def,W.hermitianMatricesFromEntries_entryTuple] using
      hc.comp (W.measurable_entryTuple N)
  refine ⟨M,fun N ω=>by dsimp [M]; positivity,?_,?_,?_⟩
  · intro N
    exact measurable_const.add (Finset.measurable_sum _ (fun s _=>hmeas s N))
  · exact (stochasticallyDominated_const (μ:=μ) 1).add_one_scale
      (stochasticallyDominated_finite_sum_unit (fun s N ω=>‖G s N ω‖) hG)
  · intro N ω s i j
    have he : ‖G s N ω i j‖≤‖G s N ω‖ :=
      (norm_le_pi_norm (G s N ω i) j).trans (norm_le_pi_norm (G s N ω) i)
    have hs : ‖G s N ω‖≤∑s,‖G s N ω‖ :=
      Finset.single_le_sum (f:=fun t : ι=>‖G t N ω‖)
        (fun t _=>norm_nonneg _) (Finset.mem_univ s)
    exact (he.trans hs).trans (by dsimp [M]; linarith)

end WignerInput
end PolynomialWigner
