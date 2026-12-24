import PolynomialWigner.PolynomialSchurGlobalOverlap
import PolynomialWigner.PolynomialSchurMicroscopicDecomposition

/-! Proposition 4.2 for the original polynomial Wigner ensemble. The global
weight bound and both reciprocal-sum budgets are derived internally. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
namespace WignerInput
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (D : DysonData (P))
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hR : RegularAt D E b) (hHol : UpperHolomorphic D)
    (w : ℕ → ℂ) (R m : ℝ) (hRbound : 0≤R) (hm : 0<m)
    (hw : ∀ᶠ N in atTop,‖w N‖≤R ∧ m≤|(w N).im|)
    (Diameter : ℕ) (Count : ℕ → Ω → ℝ) (G : ℕ → Set Ω)
    (hG : ∀D : ℝ,0<D → ∀ᶠ N in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hCount : StochasticallyDominated μ Count (fun _ => 1))
    (hdiam : ∀ᶠ N in atTop,∀ω∈G N,∀i,
      |polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω) i-E|≤(N:ℝ)^Diameter)
    (hcount : ∀ᶠ N in atTop,∀ω∈G N,∀v,1/(N:ℝ)≤v →
      particleCount (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω))
        (E-v) (E+v)≤(N:ℝ)*|Count N ω| * v)
    (htrace : ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        (((P).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1 : Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1))
    (hlocal : StochasticallyDominated μ
      (fun N ω=>‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((P).evaluate
          ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)-
        D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))

include S hR hHol hRbound hm hw hG hCount hdiam hcount htrace hlocal in
/-- Actual microscopic matrix decomposition with no supplied global spectral
weight estimate and no supplied microscopic reciprocal estimate. -/
theorem polynomialSchur_microscopic_decomposition_of_counts :
    StochasticallyDominated μ
      (fun N ω=>‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        (((P).evaluate
          (spectralParameter N E b.sigma (w N)) (fun r=>W.X N r ω))⁻¹)-b.U-
        microscopicResolvent
          (rescaledParticles (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
            (fun r=>W.hermitian N r ω)) E b.sigma) b.center (w N) • b.P‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let X := fun N ω r=>W.X N r ω
  let hX := fun N ω r=>W.hermitian N r ω
  let x := fun N ω=>polynomialMatrixEigenvalues p hp (X N ω) (hX N ω)
  let Global := fun N ω=>S.globalOverlapBudget b.P (X N ω)
  have hGlobal : StochasticallyDominated μ Global (fun _=>1) :=
    S.globalOverlapBudget_stochasticallyDominated b.P W
  have hreciprocal := microscopicReciprocalPair_stochasticallyDominated_of_counts x E b.sigma R m
    b.sigma_pos hRbound hm w hw Diameter Count hCount G hG hdiam hcount
  have hwn : ∀ᶠ N in atTop,‖w N‖≤R ∧ (w N).im≠0 := hw.mono fun N hN=>
    ⟨hN.1,abs_pos.mp (hm.trans_le hN.2)⟩
  apply S.microscopic_decomposition hp D E b hR hHol
    X hX w R hRbound hwn Global Count G hG hGlobal hCount _ _ hreciprocal htrace hlocal
  · exact Eventually.of_forall fun N ω _ i _=>
      (S.overlapEigenvectors_weight_global_bound b.P hp
        (X N ω) (hX N ω) i).trans (le_abs_self (Global N ω))
  · filter_upwards [hcount,eventually_ge_atTop 1] with N hcountN hN
    intro ω hω v hv
    apply hcountN ω hω v
    have hn : 1≤(N:ℝ) := by exact_mod_cast hN
    apply le_trans _ hv
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

end WignerInput
end PolynomialWigner
