import PolynomialWigner_Paper.SDContraction
import PolynomialWigner.SingleResolventBudget
import PolynomialWigner.MicroscopicScalarFamily
import PolynomialWigner.SchurFamilyInverseGrowth
import PolynomialWigner.UniformStochasticExpectation

noncomputable section
open Matrix MeasureTheory Filter
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)
set_option maxHeartbeats 1800000


theorem growPower {x y : ℝ} (h : x < y) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C*(N:ℝ)^x ≤ (N:ℝ)^y := by
  have he := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop C)
  filter_upwards [he,eventually_gt_atTop 0] with N hN hn
  change C ≤ (N:ℝ)^(y-x) at hN
  rw [Real.rpow_sub (by positivity : 0 < (N:ℝ))] at hN
  exact (le_div_iff₀ (by positivity : 0 < (N:ℝ)^x)).mp hN

include hr in
theorem microDom (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0) (v : ℕ → T) :
    StochasticallyDominated μ
      (fun N ω => ‖(P.evaluate (guardedSpectralParameter N E b.sigma (v N))
        (fun i => W.X N i ω))⁻¹‖) (fun _ => 1) := by
  refine ⟨Eventually.of_forall (fun _ => one_pos),?_⟩
  intro ε D hε hD
  let ξ := min (ε/2) (1/20)
  have hx : 0 < ξ := by unfold ξ; positivity
  have hy : ξ < ε := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨_,C,M,_,_,_,_,_,G,hg,h⟩ := microEvent S hp W E hr T ht hoff hx
    ((min_le_right _ _).trans_lt (by norm_num))
  filter_upwards [hg.2 D hD,growPower hy (M*C)] with N hN hn
  apply le_trans (measure_mono _) hN
  intro ω hω ha
  have hm := h N ω ha
  simp only [Set.mem_setOf_eq,abs_of_nonneg (norm_nonneg _),mul_one,
    guardedSpectralParameter_eq N E b.sigma (v N) hm.pos.ne' (sigmaPos b).ne'
      (hoff _ (v N).property)] at hω
  exact not_lt_of_ge ((hm.full _ (v N).property).trans hn) hω

include S hp in
theorem guardGrowth {ι : Type*} [Fintype ι] (σ : ℝ) (hs : σ ≠ 0)
    (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0) (v : ι → ℕ → T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℕ, ∀ N, 0<N → ∀ z : EntryIndex k N → ℂ, ∀ s i j,
      ‖((P.evaluate (guardedSpectralParameter N E σ (v s N)) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N:ℝ)*entryNormEnvelope z)^r := by
  obtain ⟨_,B,_,hB,_,hb⟩ := compact_guardedSpectralParameter_bounds E σ hs T ht hoff
  have hg (s : ι) := (S.polynomialSchurFamily hp).uniform_inverse_growth
    (fun N => guardedSpectralParameter N E σ (v s N))
    (fun _ => guardedSpectralParameter_im_ne _ _ _ _) B hB 1
    (fun N hN => by simpa only [pow_one] using hb N hN (v s N) (v s N).property)
  obtain ⟨C,hC,r,hr⟩ := uniformEntryBound_finite_family
    (fun s N (z : EntryIndex k N → ℂ) =>
      (P.evaluate (guardedSpectralParameter N E σ (v s N)) (hermitianMatricesFromEntries z))⁻¹) hg
  exact ⟨C,hC,r,fun N hN z s i j => hr s N hN z i j⟩

#print axioms microDom
end PolynomialWigner.Paper45
