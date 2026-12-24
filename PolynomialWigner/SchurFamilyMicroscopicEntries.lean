import PolynomialWigner.SchurFamilyCounting
import PolynomialWigner.RaisedMicroscopicWindow

/-! Microscopic entry control for every polynomial Schur family. The proof
uses actual ordinary entry events and deterministic Schur height descent. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1200000
namespace Pencil.PolynomialSchurFamily
variable {k d : ℕ} {P : Pencil k d} (F : P.PolynomialSchurFamily)

include F in
 theorem height_norm_bound {N : ℕ}
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (E : ℝ) {η t : ℝ} (hη : 0 < η) (hηt : η ≤ t) :
    ‖(P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) X)⁻¹‖ ≤ (t/η)*
      ‖(P.evaluate ((E:ℂ)+(t:ℂ)*Complex.I) X)⁻¹‖ := by
  let S := F.representation X hX
  rw [S.inverse_eq_schur E η hη.ne',S.inverse_eq_schur E t (hη.trans_le hηt).ne']
  exact hermitian_schur_height_norm_bound S.H S.hermitian_H E hη hηt S.D S.V S.hermitian_D

include F in
 theorem entries_of_small_raised
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀N ω r,(X N ω r).conjTranspose=X N ω r)
    (z : ℕ → ℂ) (hz : ∀N,(z N).im≠0)
    (hmeso : ∀δ : ℝ,0<δ → δ<1 → StochasticallyDominated μ
      (fun N ω=>‖(P.evaluate
        (((z N).re:ℂ)+((|(z N).im| *(N:ℝ)^δ:ℝ):ℂ)*Complex.I) (X N ω))⁻¹‖) (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>‖(P.evaluate (z N) (X N ω))⁻¹‖) (fun _=>1) := by
  refine ⟨Eventually.of_forall (fun _=>zero_lt_one),?_⟩
  intro ε q hε hq
  let δ : ℝ := min (ε/2) (1/2)
  have hδ : 0<δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδε : δ≤ε/2 := min_le_left _ _
  filter_upwards [(hmeso δ hδ hδ1).2 (ε/2) q (half_pos hε) hq,
    eventually_ge_atTop 1] with N hprob hN
  apply (measure_mono ?_).trans hprob
  intro ω hω
  simp only [Set.mem_setOf_eq,abs_norm,mul_one] at hω ⊢
  by_contra hh
  have hsmall := le_of_not_gt hh
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hη : 0 < |(z N).im| := abs_pos.mpr (hz N)
  have hηt : |(z N).im| ≤ |(z N).im| *(N:ℝ)^δ :=
    le_mul_of_one_le_right hη.le (Real.one_le_rpow hN1 hδ.le)
  have hd := F.height_norm_bound
    (X N ω) (hX N ω) (z N).re hη hηt
  have hrpow : |(z N).im| *(N:ℝ)^δ/|(z N).im|=(N:ℝ)^δ := by field_simp
  rw [hrpow,←P.inverse_norm_upper_reflection (X N ω) (hX N ω) (z N)] at hd
  have he : (N:ℝ)^δ*(N:ℝ)^(ε/2)≤(N:ℝ)^ε := by
    rw [←Real.rpow_add hNp]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  exact (not_lt_of_ge ((hd.trans (mul_le_mul_of_nonneg_left hsmall
    (Real.rpow_nonneg hNp.le _))).trans he)) hω

variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
  (hHol : UpperHolomorphic D)
  (hlimit : Tendsto D.M (cocompact ℂ) (𝓝 (WignerInput.polynomialBlockTraceLimit F.backgroundPolynomial)))
  (E : ℝ) (hR : ConditionR D E)
include F hP hHol hlimit hR

theorem guarded_microscopic_entries
    (σ : ℝ) (hσ : 0 < σ)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im ≠ 0) (v : ℕ → K) :
    StochasticallyDominated μ
      (fun N ω => ‖(P.evaluate (guardedSpectralParameter N E σ (v N))
        (fun r => W.X N r ω))⁻¹‖) (fun _ => 1) := by
  obtain ⟨a,ha,hentry⟩ := F.ordinary_single_entry_events W hP D hHol hlimit E hR
  apply F.entries_of_small_raised μ (fun N ω r => W.X N r ω)
    (fun N ω r => W.hermitian N r ω)
    (fun N => guardedSpectralParameter N E σ (v N))
    (fun N => guardedSpectralParameter_im_ne N E σ (v N))
  intro δ hδ hδ1
  let z : ℕ → ℂ := fun N => ((guardedSpectralParameter N E σ (v N)).re:ℂ)+
    ((|(guardedSpectralParameter N E σ (v N)).im| *(N:ℝ)^δ:ℝ):ℂ)*Complex.I
  have hwindow : ∀ᶠ N : ℕ in atTop,
      |(z N).re-E| ≤ a ∧ (N:ℝ)^(δ/2-1) ≤ (z N).im ∧ (z N).im ≤ 1 := by
    filter_upwards [eventually_guarded_raised_window E σ a δ hσ ha hδ hδ1 K hK hoff] with N hN
    simpa [z] using hN (v N) (v N).property
  exact (hentry (δ/2) (half_pos hδ) (by linarith) z hwindow).some.stochasticallyDominated

end Pencil.PolynomialSchurFamily
end PolynomialWigner
