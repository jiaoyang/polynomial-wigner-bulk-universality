import PolynomialWigner.OrdinaryBootstrapEvent
import PolynomialWigner.OrdinaryBootstrapBudget

/-! A proved weak ordinary entrywise local law. The original Wigner sources,
finite spectral descent and numerical guards have all been discharged. Sharp
entrywise and optimal averaged rates are separate subsequent improvements. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

 def WeakOrdinaryEntrywiseLaw (W : WignerInput k β Ω μ) (P : Pencil k d)
    (D : DysonData P) (E δ : ℝ) : Prop :=
  ∀γ : ℝ,0<γ→γ≤1→∀s : ℝ,0<s→∀ᶠ N : ℕ in atTop,
    μ {ω | ∃z : ℂ,|z.re-E|≤δ ∧ ((N+1:ℕ):ℝ)^(γ-1)≤z.im ∧ z.im≤1 ∧
      ((N+1:ℕ):ℝ)^(-(γ/16))<P.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)}≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s))

namespace WignerInput
variable (W : WignerInput k β Ω μ)

/-- The only nonlocal inputs are actual polynomial coefficient control and
averaged high-height branch initialization. Both are proved for the canonical
minimal pencil in the next module. -/
theorem weak_ordinary_entrywise_law_of_initialization (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D)
    (hcoeff : ∀ε : ℝ,0<ε→Nonempty (UniformSchurCoefficientEvent W P ε))
    (hmean : ∀h : ℝ,0<h→∀ρ : ℝ,0<ρ→∀s : ℝ,0<s→∀ᶠ N : ℕ in atTop,
      μ {ω | ∃x : ℝ,ρ<‖P.resolventMean ((x:ℂ)+((((N+1:ℕ):ℝ)^h:ℝ):ℂ)*Complex.I)
        (fun r=>W.X (N+1) r ω)-D.M ((x:ℂ)+((((N+1:ℕ):ℝ)^h:ℝ):ℂ)*Complex.I)‖}≤
          ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s))) :
    ∃δ : ℝ,0<δ ∧ WeakOrdinaryEntrywiseLaw W P D E δ := by
  obtain ⟨R⟩ := conditionR_regularRectangleControl D E hR hHol
  refine ⟨R.width,R.width_pos,?_⟩
  intro γ hγ hγone s hs
  obtain ⟨rmean,c,hrmean,hc,hc1,hbudget⟩ := exists_ordinaryBootstrapBudget R hγ hγone
  obtain ⟨O⟩ := hcoeff (γ/256) (by positivity)
  have hm : ∀s : ℝ,0<s→∀ᶠ N : ℕ in atTop,
      μ {ω | ∃x : ℝ,rmean<‖P.resolventMean ((x:ℂ)+(ordinaryHeight γ N:ℂ)*Complex.I)
        (fun r=>W.X (N+1) r ω)-D.M ((x:ℂ)+(ordinaryHeight γ N:ℂ)*Complex.I)‖}≤
          ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) := by
    intro s hs
    exact hmean (γ/16) (by positivity) rmean hrmean s hs
  have hprob := W.ordinary_rectangle_probability_of_numerics P hP D E R γ rmean c
    hγ hrmean O hbudget hm s hs
  filter_upwards [hprob] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨z,hre,him,hupper,hbad⟩
  refine ⟨z,?_,?_⟩
  · have hH : (1:ℝ)≤ordinaryHeight γ N := Real.one_le_rpow
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) (by positivity)
    exact ⟨⟨by linarith [(abs_le.mp hre).1],by linarith [(abs_le.mp hre).2]⟩,him,hupper.trans hH⟩
  · have hr : ordinaryRadius γ c N≤((N+1:ℕ):ℝ)^(-(γ/16)) := by
      exact (mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (by positivity) _)).trans_eq (one_mul _)
    exact hr.trans_lt hbad

end WignerInput
end PolynomialWigner
