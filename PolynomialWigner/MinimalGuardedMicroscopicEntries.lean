import PolynomialWigner.RegularMicroscopicScalarControl

/-! The original raised-height entry laws yield the precise guarded
microscopic single-resolvent field used in the scalar hierarchy. -/
noncomputable section
open Filter MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Minimal
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀ r, polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))

include hnil ho

/-- The sign choice follows the actual spectral parameter, including
sequences that change half-plane infinitely often. -/
theorem polynomialMinimalPencil_entries_of_raised
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ N ω r,(X N ω r).conjTranspose=X N ω r)
    (z : ℕ → ℂ) (hz : ∀ N,(z N).im≠0)
    (hmeso : ∀ δ : ℝ,0<δ → StochasticallyDominated μ
      (fun N ω=>‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
        (((z N).re:ℂ)+((|(z N).im| * (N:ℝ)^δ:ℝ):ℂ)*Complex.I) (X N ω))⁻¹‖) (fun _=>1)) :
    StochasticallyDominated μ
      (fun N ω=>‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate (z N) (X N ω))⁻¹‖)
      (fun _=>1) := by
  let sign := fun N=>decide (0≤(z N).im)
  have hh := polynomialMinimalPencil_microscopic_entries_both_signs p hp b₀ hnil hb hr ho hs B
    μ X hX (fun N=>(z N).re) (fun N=>|(z N).im|)
    (Eventually.of_forall fun N=>abs_pos.mpr (hz N)) hmeso sign
  have he (N : ℕ) : ((z N).re:ℂ)+
      ((if sign N then |(z N).im| else -|(z N).im|:ℝ):ℂ)*Complex.I=z N := by
    have hi : (if sign N then |(z N).im| else -|(z N).im|)=(z N).im := by
      by_cases h : 0≤(z N).im
      · simp [sign,h,abs_of_nonneg h]
      · simp [sign,h,abs_of_neg (lt_of_not_ge h)]
    rw [hi]
    exact Complex.re_add_im (z N)
  simpa only [he] using hh

/-- Direct guarded-parameter specialization, with no microscopic bound as
an input. Every supplied bound is at an arbitrarily raised height. -/
theorem polynomialMinimalPencil_guarded_entries
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ N ω r,(X N ω r).conjTranspose=X N ω r)
    (E σ : ℝ) (w : ℕ → ℂ)
    (hmeso : ∀ δ : ℝ,0<δ → StochasticallyDominated μ
      (fun N ω=>‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
        (((guardedSpectralParameter N E σ (w N)).re:ℂ)+
          ((|(guardedSpectralParameter N E σ (w N)).im| * (N:ℝ)^δ:ℝ):ℂ)*Complex.I) (X N ω))⁻¹‖)
      (fun _=>1)) :
    StochasticallyDominated μ
      (fun N ω=>‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
        (guardedSpectralParameter N E σ (w N)) (X N ω))⁻¹‖) (fun _=>1) :=
  polynomialMinimalPencil_entries_of_raised p hp b₀ hnil hb hr ho hs B μ X hX
    (fun N=>guardedSpectralParameter N E σ (w N))
    (fun N=>guardedSpectralParameter_im_ne N E σ (w N)) hmeso

end Minimal
end PolynomialWigner
