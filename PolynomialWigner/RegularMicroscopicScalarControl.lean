import PolynomialWigner.UniformMicroscopicHierarchy
import PolynomialWigner.RegularScalarQuadratic
import PolynomialWigner.MinimalMicroscopicEntries
import PolynomialWigner.MinimalMicroscopicDecomposition

/-! Scalar microscopic control and the quadratic channel from actual
single-resolvent entries and the regular microscopic matrix decomposition. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000

/-- The guarded microscopic displacement is smaller than the N⁻¹/⁶ scale
on every fixed compact parameter set away from the real axis. -/
theorem guardedSpectralParameter_displacement_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E σ : ℝ) (hσ : σ≠0) (K : Set ℂ) (hK : IsCompact K)
    (hoff : ∀w∈K,w.im≠0) (v : ℕ → K) :
    StochasticallyDominated μ
      (fun N (_ : Ω)=>‖guardedSpectralParameter N E σ (v N)-(E:ℂ)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  obtain ⟨R,hR⟩ := (hK.image continuous_norm).bddAbove
  have hr (N : ℕ) : ‖(v N:ℂ)‖≤|R| := (hR ⟨v N,(v N).property,rfl⟩).trans (le_abs_self R)
  apply stochasticallyDominated_of_bound
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  · filter_upwards [eventually_constant_le_nat_rpow (|R|/|σ|) ((5:ℝ)/6) (by norm_num),
      eventually_ge_atTop 1] with N hlarge hN
    intro ω
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    rw [abs_of_nonneg (norm_nonneg _),guardedSpectralParameter_eq N E σ (v N) (by omega) hσ
      (hoff _ (v N).property),spectralParameter_norm_sub]
    calc
      _ ≤ |R|/((N:ℝ)*|σ|) := div_le_div_of_nonneg_right (hr N) (by positivity)
      _ = (|R|/|σ|)*(N:ℝ)⁻¹ := by ring
      _ ≤ (N:ℝ)^((5:ℝ)/6)*(N:ℝ)⁻¹ := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = (N:ℝ)^(-(1:ℝ)/6) := by
        rw [←Real.rpow_neg_one,←Real.rpow_add hn]
        congr 1
        norm_num

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- A normalized distinguished trace is bounded by the actual entry maximum.
The spectral realization is identified using its characteristic polynomial. -/
theorem microscopic_scalar_of_single {d : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (P : Pencil k d) (hP : P.Realizes p)
    (L : SpectralRealization W p) (E σ U : ℝ) (hσ : σ≠0)
    (w : ℕ → ℂ) (hw : ∀ᶠ N in atTop,(w N).im≠0)
    (hsingle : StochasticallyDominated μ
      (fun N ω=>‖(P.evaluate (guardedSpectralParameter N E σ (w N)) (fun r=>W.X N r ω))⁻¹‖)
      (fun _=>1)) :
    StochasticallyDominated μ
      (fun N ω=>‖microscopicResolvent (scaledParticles L E σ N ω) (U/σ) (w N)‖)
      (fun _=>1) := by
  let B : ℝ := ‖(σ:ℂ)⁻¹‖+‖((U/σ:ℝ):ℂ)‖
  have hB : 0≤B := by dsimp [B]; positivity
  have hh := (hsingle.const_mul B).add_one_scale (stochasticallyDominated_const (μ:=μ) B)
  apply hh.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [hw,eventually_ge_atTop 1] with N hwN hN
  intro ω
  let S := microscopicScalarTrace d N E σ U (w N)
  let G := (P.evaluate (guardedSpectralParameter N E σ (w N)) (fun r=>W.X N r ω))⁻¹
  have hcoeff : ‖S.scale‖*(∑ a,∑ b,‖S.B a b‖)≤B := by
    have hd : (∑ a : Fin (d+1),∑ b : Fin (d+1),‖distinguished d a b‖)=1 := by
      have he (a b : Fin (d+1)) : ‖distinguished d a b‖=if a=0 then (if b=0 then 1 else 0) else 0 := by
        simp only [distinguished]; split_ifs <;> simp_all
      simp_rw [he]
      simp
    change ‖(σ:ℂ)⁻¹‖*(∑ a,∑ b,‖distinguished d a b‖)≤B
    rw [hd,mul_one]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hshift : ‖S.shift‖≤B := by
    change ‖-((U/σ:ℝ):ℂ)‖≤B
    rw [norm_neg]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hb := S.matrixValue_bound P (fun r=>W.X N r ω) ‖G‖ B (norm_nonneg _) (by omega)
    hcoeff hshift (fun i j=>Matrix.norm_entry_le_entrywise_sup_norm G)
  have hvalue : S.matrixValue P (fun r=>W.X N r ω)=
      microscopicResolvent (scaledParticles L E σ N ω) (U/σ) (w N) := by
    rw [microscopicScalarTrace_matrixValue P p hp hP _ (fun r=>W.hermitian N r ω)
      E σ U _ (by omega) hσ hwN]
    exact L.microscopicResolvent_canonical hp N ω E σ (U/σ) _
  rw [hvalue] at hb
  change |‖microscopicResolvent (scaledParticles L E σ N ω) (U/σ) (w N)‖|≤|B*‖G‖+B|
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (show 0≤B*‖G‖+B by positivity)]
  exact hb

/-- The spectral comparison remainder is the actual physical mean
remainder for every realization of the characteristic polynomial. -/
theorem microscopic_decomposition_of_canonical {d : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (P : Pencil k d) (L : SpectralRealization W p)
    (E : ℝ) (b : BoundaryData d) (w : ℕ → ℂ)
    (hw : ∀ᶠ N in atTop,(w N).im≠0)
    (hcanonical : StochasticallyDominated μ (fun N ω=>
      ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        ((P.evaluate (spectralParameter N E b.sigma (w N)) (fun r=>W.X N r ω))⁻¹)-b.U-
        microscopicResolvent
          (rescaledParticles (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
            (fun r=>W.hermitian N r ω)) E b.sigma) b.center (w N) • b.P‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6))) :
    StochasticallyDominated μ (fun N ω=>
      ‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent (guardedSpectralParameter N E b.sigma (w N))
        (fun r=>W.X N r ω))-b.U-
        microscopicResolvent (scaledParticles L E b.sigma N ω) b.center (w N) • b.P‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  apply hcanonical.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [hw,eventually_ge_atTop 1] with N hwN hN
  intro ω
  rw [guardedSpectralParameter_eq N E b.sigma (w N) (by omega) (ne_of_gt b.sigma_pos) hwN]
  change |‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
      ((P.evaluate (spectralParameter N E b.sigma (w N)) (fun r=>W.X N r ω))⁻¹)-b.U-
      microscopicResolvent (scaledParticles L E b.sigma N ω) b.center (w N) • b.P‖|≤_
  simpa only [polynomialMatrixEigenvalues,L.microscopicResolvent_canonical hp] using le_rfl

/-- Lemma 4.5 for the genuine physical mean and measurable particle
realization, deriving its scalar control from single-resolvent entries. -/
theorem microscopic_quadratic_of_regular_decomposition {d : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (P : Pencil k d) (hP : P.Realizes p)
    (D : DysonData P) (L : SpectralRealization W p) (E : ℝ)
    (b : BoundaryData d) (hreg : RegularAt D E b)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ℕ → K)
    (hsingle : StochasticallyDominated μ
      (fun N ω=>‖(P.evaluate (guardedSpectralParameter N E b.sigma (v N)) (fun r=>W.X N r ω))⁻¹‖)
      (fun _=>1))
    (hdecomp : StochasticallyDominated μ (fun N ω=>
      ‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent (guardedSpectralParameter N E b.sigma (v N))
        (fun r=>W.X N r ω))-b.U-
        microscopicResolvent (scaledParticles L E b.sigma N ω) b.center (v N) • b.P‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6))) :
    StochasticallyDominated μ (fun N ω=>
      ‖quadraticDefect (d+1) (P.constant (guardedSpectralParameter N E b.sigma (v N))) (varianceMap P.K)
        (physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent (guardedSpectralParameter N E b.sigma (v N))
          (fun r=>W.X N r ω)))-Matrix.trace (varianceMap P.K b.P*b.P)*
        (microscopicResolvent (scaledParticles L E b.sigma N ω) b.center (v N)^2+1)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  have hs := W.microscopic_scalar_of_single p hp P hP L E b.sigma (b.U 0 0).re
    (ne_of_gt b.sigma_pos) (fun N=>v N) (Eventually.of_forall fun N=>hoff _ (v N).property) hsingle
  have hδ := guardedSpectralParameter_displacement_stochasticallyDominated μ E b.sigma
    (ne_of_gt b.sigma_pos) K hK hoff v
  have ha : ∀ᶠ N : ℕ in atTop,(N:ℝ)^(-(1:ℝ)/6)≤1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
  have hh := P.scalar_quadratic_from_regular_decomposition D E b hreg
    (fun N ω=>physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent (guardedSpectralParameter N E b.sigma (v N)) (fun r=>W.X N r ω)))
    (fun N ω=>microscopicResolvent (scaledParticles L E b.sigma N ω) b.center (v N))
    (fun N _=>guardedSpectralParameter N E b.sigma (v N)-(E:ℂ))
    (fun N=>(N:ℝ)^(-(1:ℝ)/6)) ha hdecomp hs hδ
  have he (z : ℂ) : (E:ℂ)+(z-(E:ℂ))=z := by ring
  simpa only [he] using hh

/-- Assemble the actual hierarchy input without a separate scalar or
quadratic estimate hypothesis. The latter follow from regularity and the
already proved microscopic physical-mean decomposition. -/
theorem microscopic_scalar_estimates_of_regular_decomposition {d : ℕ}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (P : Pencil k d) (hP : P.Realizes p)
    (D : DysonData P) (L : SpectralRealization W p) (E : ℝ)
    (b : BoundaryData d) (hreg : RegularAt D E b)
    (hsingle : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
      StochasticallyDominated μ
        (fun N ω=>‖(P.evaluate (guardedSpectralParameter N E b.sigma (v N)) (fun r=>W.X N r ω))⁻¹‖)
        (fun _=>1))
    (hdecomp : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
      StochasticallyDominated μ (fun N ω=>
        ‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent (guardedSpectralParameter N E b.sigma (v N))
          (fun r=>W.X N r ω))-b.U-
          microscopicResolvent (scaledParticles L E b.sigma N ω) b.center (v N) • b.P‖)
        (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (htranspose : β=.one →∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
      StochasticallyDominated μ (fun N ω=>
        ‖P.scalarTransposeContraction (P.physicalResolvent (guardedSpectralParameter N E b.sigma (v N))
          (fun r=>W.X N r ω))-Matrix.trace (varianceMap P.K b.P*b.P)*
          resolventDerivative (scaledParticles L E b.sigma N ω) (v N)‖)
        (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hinteraction : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v z : ℕ → K,
      StochasticallyDominated μ (fun N ω=>
        ‖P.scalarInteraction β (b.sigma:ℂ)
          (P.physicalResolvent (guardedSpectralParameter N E b.sigma (v N)) (fun r=>W.X N r ω))
          (P.physicalResolvent (guardedSpectralParameter N E b.sigma (z N)) (fun r=>W.X N r ω))-
          Matrix.trace (varianceMap P.K b.P*b.P)*(2/β.value)*
            PolynomialWigner.interaction (scaledParticles L E b.sigma N ω) (v N) (z N)‖)
        (fun N=>(N:ℝ)^(-(1:ℝ)/6))) :
    MicroscopicScalarEstimates W P L E b.sigma (b.U 0 0).re (Matrix.trace (varianceMap P.K b.P*b.P)) := by
  refine ⟨hsingle,?_,?_,htranspose,hinteraction⟩
  · intro K hK hoff v
    exact W.microscopic_scalar_of_single p hp P hP L E b.sigma (b.U 0 0).re
      (ne_of_gt b.sigma_pos) (fun N=>v N) (Eventually.of_forall fun N=>hoff _ (v N).property)
      (hsingle K hK hoff v)
  · intro K hK hoff v
    exact W.microscopic_quadratic_of_regular_decomposition p hp P hP D L E b hreg
      K hK hoff v (hsingle K hK hoff v) (hdecomp K hK hoff v)

end WignerInput
end PolynomialWigner
