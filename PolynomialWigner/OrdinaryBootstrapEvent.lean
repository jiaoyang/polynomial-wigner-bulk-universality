import PolynomialWigner.OrdinaryBootstrapNumerics
import PolynomialWigner.SchurCoefficientEvents
import PolynomialWigner.ShiftedPolynomialTail

/-! The original Wigner input gives one overwhelming ordinary-bootstrap event.
The only initialization premise is the averaged high-height convergence proved
from actual polynomial/Fock moment matching. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem ordinary_rectangle_probability_of_numerics (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (E : ℝ) (R : RegularRectangleControl D E)
    (γ rmean c : ℝ) (hγ : 0<γ) (hrmean : 0<rmean)
    (O : UniformSchurCoefficientEvent W P (γ/256))
    (hbudget : ∀ᶠ N : ℕ in atTop,OrdinaryBootstrapNumerics R γ rmean c N)
    (hmean : ∀s : ℝ,0<s→∀ᶠ N : ℕ in atTop,
      μ {ω | ∃x : ℝ,rmean<‖P.resolventMean ((x:ℂ)+(ordinaryHeight γ N:ℂ)*Complex.I)
        (fun r=>W.X (N+1) r ω)-D.M ((x:ℂ)+(ordinaryHeight γ N:ℂ)*Complex.I)‖}≤
          ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)))
    (s : ℝ) (hs : 0<s) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃z∈spectralRectangle (E-R.width) (E+R.width) (ordinaryLowerHeight γ N) (ordinaryHeight γ N),
        ordinaryRadius γ c N<P.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)}≤
          ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) := by
  classical
  let ι := fun N=>Fin (ordinaryMesh N+1) × Fin (ordinaryMesh N+1)
  let z := fun N (j : ι N)=>spectralGridPoint (E-R.width) (E+R.width)
    (ordinaryLowerHeight γ N) (ordinaryHeight γ N) (ordinaryMesh N) (ordinaryMesh N) j
  have hcard : ∀ᶠ N : ℕ in atTop,(Fintype.card (ι N):ℝ)≤(4*2^(2*(5+1)):ℝ)*(N:ℝ)^(2*(5+1)) := by
    exact eventually_polynomialSpectralGridIndex_card_le 5 1
  have htail : 0<2*s+2 := by linarith
  have hcon := W.schurConcentrationAt_uniform_grid P ι z (2*(5+1)) (4*2^(2*(5+1)))
    (by positivity) hcard (γ/256) (2*s+2) (by positivity) htail
  filter_upwards [hbudget,hcon,O.tail (2*s+2) htail,hmean (2*s+2) htail,
    eventually_ge_atTop 2] with N hb hc ho hm hN
  let B : Set Ω := {ω | ∃x : ℝ,rmean<‖P.resolventMean ((x:ℂ)+(ordinaryHeight γ N:ℂ)*Complex.I)
    (fun r=>W.X (N+1) r ω)-D.M ((x:ℂ)+(ordinaryHeight γ N:ℂ)*Complex.I)‖}
  let C : Set Ω := {ω | ¬∀j : ι N,W.SchurConcentrationAt (N:=N) P (z N j) ((N:ℝ)^(γ/256)) ω}
  have hfail : {ω | ∃z∈spectralRectangle (E-R.width) (E+R.width) (ordinaryLowerHeight γ N) (ordinaryHeight γ N),
      ordinaryRadius γ c N<P.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)}⊆((O.good N)ᶜ∪B)∪C := by
    intro ω hω
    by_contra hnot
    have hgood : ω∈O.good N := by
      by_contra hh
      exact hnot (Or.inl (Or.inl hh))
    have hmeanGood : ∀x : ℝ,‖P.resolventMean ((x:ℂ)+(ordinaryHeight γ N:ℂ)*Complex.I)
        (fun r=>W.X (N+1) r ω)-D.M ((x:ℂ)+(ordinaryHeight γ N:ℂ)*Complex.I)‖≤rmean := by
      intro x
      by_contra hh
      exact hnot (Or.inl (Or.inr ⟨x,lt_of_not_ge hh⟩))
    have hconGood : ∀j : ι N,W.SchurConcentrationAt (N:=N) P (z N j) (ordinaryCoefficient γ N) ω := by
      have hraw : ∀j : ι N,W.SchurConcentrationAt (N:=N) P (z N j) ((N:ℝ)^(γ/256)) ω := by
        by_contra hh
        exact hnot (Or.inr hh)
      intro j
      apply (hraw j).mono W
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ N) (by positivity)
    obtain ⟨S,hSD,hSV⟩ := O.full N ω hgood
    have hminor (i : Fin (N+1)) := O.minor N (by omega : 0<N) i ω hgood
    choose T hTD hTV using hminor
    have hmesh : 0<ordinaryMesh N := by unfold ordinaryMesh; positivity
    have hlip : 0≤rectangleLipschitzScale ((N+1:ℕ):ℝ) (ordinaryLowerHeight γ N)
        (ordinaryCoefficient γ N) R.lipschitz := by
      unfold rectangleLipschitzScale
      have h := R.lipschitz_pos
      positivity
    have hgap : P.branchErrorScale ((N+1:ℕ):ℝ) (ordinaryLowerHeight γ N) R.bound R.bound
        (ordinaryRadius γ c N) (R.inverseConstant*ordinaryHeight γ N) (ordinaryCoefficient γ N)+
        rectangleLipschitzScale ((N+1:ℕ):ℝ) (ordinaryLowerHeight γ N) (ordinaryCoefficient γ N) R.lipschitz*
          ((ordinaryHeight γ N-ordinaryLowerHeight γ N)/(ordinaryMesh N:ℝ))≤ordinaryRadius γ c N := by
      apply le_trans _ hb.total_small
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ hlip
      have hwidth : 0≤2*R.width/(ordinaryMesh N:ℝ) := by have h:=R.width_pos; positivity
      linarith
    have hresult := W.ordinary_rectangle_bootstrap P hP D E R ω
      (ordinaryLowerHeight γ N) (ordinaryHeight γ N) (ordinaryCoefficient γ N)
      (ordinaryRadius γ c N) rmean hb.lower_pos hb.height_one hb.lower_le_height
      hb.coefficient_nonneg hb.coefficient_le_height hb.radius_nonneg hb.radius_le_one hrmean.le
      (ordinaryMesh N) (ordinaryMesh N) hmesh hmesh S hSD hSV T hTD hTV
      hconGood (fun i=>hmeanGood _) hb.mean_small hb.diagonal_small hb.initial_small hb.inverse_small
      hb.branch_small hgap
    obtain ⟨w,hw,hwbad⟩ := hω
    exact (not_lt_of_ge ((hresult w hw).trans hb.total_small)) hwbad
  have hshift : ENNReal.ofReal (((N+1:ℕ):ℝ)^(-(2*s+2)))≤ENNReal.ofReal ((N:ℝ)^(-(2*s+2))) := by
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_exponent_nonpos (by exact_mod_cast (show 0<N by omega))
      (by exact_mod_cast Nat.le_succ N) (by linarith)
  have hsum := (measure_union_le ((O.good N)ᶜ∪B) C).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add (ho.trans hshift) (hm.trans hshift))) hc)
  exact (measure_mono hfail).trans (hsum.trans (three_ennreal_tail_le_shifted hN hs.le))

end WignerInput
end PolynomialWigner
