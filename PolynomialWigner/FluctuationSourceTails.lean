import PolynomialWigner.FluctuationSourceLaw
import PolynomialWigner.UniformFluctuationMarkov

/-! Uniform tails for the genuine averaged centered inverse source, obtained
from individual minor-word moments by the proved singleton expansion. -/
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
local instance fluctuationTailMatrixMeasurable {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) := inferInstanceAs (MeasurableSpace (m → n → R))
local instance fluctuationTailMatrixBorel {m n : Type*} [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := inferInstanceAs (BorelSpace (m → n → ℂ))
namespace WignerInput
open FluctuationWord
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
set_option maxHeartbeats 1000000

/-- The input moments are for one centered word at a time. The improvement
for the row average is derived by exact resolvent expansion and counting. -/
theorem averaged_centered_inverse_uniform_tail
    (P : Pencil k d) {p : NCPolynomial k} (hP : P.Realizes p)
    {ι : ℕ → Type*} (z : ∀N,ι N→ℂ)
    (φ : ∀N,ι N→InternalMatrix d →+ ℂ) (hφ : ∀N u,Measurable (φ N u))
    (ψ : ∀N,ι N→ℝ)
    (hgeometry : ∀ᶠ N : ℕ in atTop,∀u,
      (z N u).im≠0 ∧ 0<ψ N u ∧ ψ N u≤1 ∧ 1≤(N+1:ℝ)*(ψ N u)^2)
    (hraw : ∀ᶠ N : ℕ in atTop,∀u,∀f : Factor (Fin (N+1)),f.Valid →
      AllNormMoments (Measure.pi (W.entryMarginal (N+1))) (rawFactor P (z N u) (φ N u) f))
    (hmoment : ∀q : ℕ,0<q → ∀ᶠ N : ℕ in atTop,∀u,
      ∀(U : Finset (Fin (N+1))) (g : Factor (Fin (N+1))),U.card≤q+q →
      (∀b∈g.word,b.Valid ∧ b.Supported U g.root) → PrimitiveAtZero g →
      g.word.length≤5*(q+q) →
      (∫x,‖centeredFactor (W.entryMarginal (N+1)) P (z N u) (φ N u) g x‖^(q+q)
        ∂Measure.pi (W.entryMarginal (N+1)))≤(N+1:ℝ)*(ψ N u)^(g.degree*(q+q)))
    {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,∀u,
      μ {ω | (N+1:ℝ)^ε*(ψ N u)^2<
        ‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P (z N u) (φ N u)
          (W.entryTuple (N+1) ω)‖}≤ENNReal.ofReal ((N+1:ℝ)^(-D)) := by
  apply uniform_norm_tail_of_polynomial_even_moments
    (fun N u ω=>averagedCenteredInverseEntry (W.entryMarginal (N+1)) P (z N u) (φ N u)
      (W.entryTuple (N+1) ω)) (fun N u=>(ψ N u)^2)
  · filter_upwards [hgeometry] with N hN
    exact fun u=>pow_pos (hN u).2.1 _
  · intro q hq
    let n := q+q
    let C : ℝ := (n+1:ℝ)*(n:ℝ)^n*(5*n+1:ℝ)^n
    refine ⟨C,by dsimp [C]; positivity,?_⟩
    filter_upwards [hgeometry,hraw,hmoment q hq] with N hgeom hr hm
    intro u
    have hn : 0<n := by dsimp [n]; omega
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have hN : (0:ℝ)<N+1 := by positivity
    let B : ℝ := (N+1:ℝ)^(1/(n:ℝ))
    have hB : 0<B := Real.rpow_pos_of_pos hN _
    have hBn : B^n=(N+1:ℝ) := by
      dsimp [B]
      rw [←Real.rpow_mul_natCast hN.le,one_div_mul_cancel hnR.ne',Real.rpow_one]
    have hint := averagedCenteredInverseEntry_even_integrable (W.entryMarginal (N+1))
      P (z N u) (φ N u) (hr u) q
    have hint' := (W.integrable_averagedCenteredInverseEntry_norm_pow_iff
      P (z N u) (φ N u) (hφ N u) (q+q)).mp hint
    refine ⟨by simpa only [two_mul] using hint',?_⟩
    have hbound := actual_averaged_inverse_entry_even_moment (W.entryMarginal (N+1))
      P hP (z N u) (hgeom u).1 (φ N u) (hr u) q hq B (ψ N u) hB
      (hgeom u).2.1 (hgeom u).2.2.1 (hgeom u).2.2.2 (by
        intro U g hU hg hprim hlen
        have hh := hm u U g hU hg hprim hlen
        simpa only [mul_pow,hBn,←pow_mul,n] using hh)
    rw [W.integral_averagedCenteredInverseEntry_norm_pow P (z N u) (φ N u) (hφ N u)] at hbound
    have hBn' : B^(q+q)=(N+1:ℝ) := hBn
    rw [hBn'] at hbound
    convert hbound using 1 <;> dsimp [C,n] <;> push_cast <;> ring
  · exact hε
  · exact hD

end WignerInput
end PolynomialWigner
