import PolynomialWigner.MinimalGuardedMicroscopicEntries
import PolynomialWigner.SharpOrdinaryEvents

/-! Microscopic descent uses only arbitrarily small raised heights within the ordinary strip. -/
noncomputable section
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1200000

theorem Pencil.inverse_norm_upper_reflection {k d N : ℕ} (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) (z : ℂ) :
    ‖(P.evaluate z X)⁻¹‖=‖(P.evaluate ((z.re:ℂ)+((|z.im|:ℝ):ℂ)*Complex.I) X)⁻¹‖ := by
  by_cases hz : 0≤z.im
  · rw [abs_of_nonneg hz,Complex.re_add_im]
  · have he : ((z.re:ℂ)+((|z.im|:ℝ):ℂ)*Complex.I)=star z := by
      apply Complex.ext <;> simp [abs_of_neg (lt_of_not_ge hz)]
    rw [he,P.evaluate_adjoint X hX,←Matrix.conjTranspose_nonsing_inv,Matrix.norm_conjTranspose]

section Minimal
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
local notation "P" => polynomialMinimalPencil p hp b₀ hb hr hs B
include hnil ho

theorem polynomialMinimalPencil_entries_of_small_raised
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀N ω r,(X N ω r).conjTranspose=X N ω r)
    (z : ℕ → ℂ) (hz : ∀N,(z N).im≠0)
    (hmeso : ∀δ : ℝ,0<δ → δ<1 → StochasticallyDominated μ
      (fun N ω=>‖((P).evaluate
        (((z N).re:ℂ)+((|(z N).im| *(N:ℝ)^δ:ℝ):ℂ)*Complex.I) (X N ω))⁻¹‖) (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>‖((P).evaluate (z N) (X N ω))⁻¹‖) (fun _=>1) := by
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
  have hd := polynomialMinimalPencil_height_norm_bound p hp b₀ hnil hb hr ho hs B
    (X N ω) (hX N ω) (z N).re hη hηt
  have hrpow : |(z N).im| *(N:ℝ)^δ/|(z N).im|=(N:ℝ)^δ := by field_simp
  rw [hrpow,←(P).inverse_norm_upper_reflection (X N ω) (hX N ω) (z N)] at hd
  have he : (N:ℝ)^δ*(N:ℝ)^(ε/2)≤(N:ℝ)^ε := by
    rw [←Real.rpow_add hNp]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  exact (not_lt_of_ge ((hd.trans (mul_le_mul_of_nonneg_left hsmall
    (Real.rpow_nonneg hNp.le _))).trans he)) hω

end Minimal
end PolynomialWigner
