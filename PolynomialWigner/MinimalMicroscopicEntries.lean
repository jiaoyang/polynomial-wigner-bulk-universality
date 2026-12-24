import PolynomialWigner.MicroscopicEntryControl
import PolynomialWigner.MinimalSchurDecomposition

/-! Height descent and microscopic stochastic entry control for the SAME
constructed minimal self-adjoint polynomial pencil. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Minimal
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))

include hN ho

theorem polynomialMinimalPencil_height_norm_bound {N : ℕ}
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r)
    (E : ℝ) {η t : ℝ} (hη : 0<η) (hηt : η≤t) :
    ‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
      ((E:ℂ)+(η:ℂ)*Complex.I) X)⁻¹‖≤(t/η)*
    ‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
      ((E:ℂ)+(t:ℂ)*Complex.I) X)⁻¹‖ := by
  rw [polynomialMinimalPencil_schur_decomposition p hp b₀ hN hb hr ho hs B X hX _
      (by simpa using hη.ne'),
    polynomialMinimalPencil_schur_decomposition p hp b₀ hN hb hr ho hs B X hX _
      (by simpa using (hη.trans_le hηt).ne')]
  exact hermitian_schur_height_norm_bound (evalMatrix p X) (hp N X hX) E hη hηt
    (minimalSchurBackground p b₀ hb hr B X) (minimalSchurLift p b₀ hb hr B X)
    (minimalSchurBackground_hermitian p hp b₀ hN hb hr ho hs B X hX)

/-- The actual minimal-pencil inverse has microscopic entry control once the
ordinary mesoscopic entry law is known at every raised height. -/
theorem polynomialMinimalPencil_microscopic_entries_both_signs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ N ω r, (X N ω r).conjTranspose=X N ω r)
    (E η : ℕ → ℝ) (hη : ∀ᶠ N in atTop, 0<η N)
    (hmeso : ∀ δ : ℝ, 0<δ → StochasticallyDominated μ
      (fun N ω => ‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
        ((E N:ℂ)+(η N*(N:ℝ)^δ:ℝ)*Complex.I) (X N ω))⁻¹‖) (fun _ => 1)) (sign : ℕ → Bool) :
    StochasticallyDominated μ
      (fun N ω => ‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
        ((E N:ℂ)+((if sign N then η N else -η N):ℝ)*Complex.I) (X N ω))⁻¹‖) (fun _ => 1) := by
  let G := fun N ω t => schurHermitianResolvent
    (minimalSchurBackground p b₀ hb hr B (X N ω))
    (minimalSchurLift p b₀ hb hr B (X N ω)) (evalMatrix p (X N ω)) (E N) t
  have he (N : ℕ) (ω : Ω) (t : ℝ) (ht : t≠0) :
      ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate
        ((E N:ℂ)+(t:ℂ)*Complex.I) (X N ω))⁻¹=G N ω t :=
    polynomialMinimalPencil_schur_decomposition p hp b₀ hN hb hr ho hs B
      (X N ω) (hX N ω) _ (by simpa using ht)
  have hcomp (δ : ℝ) (hδ : 0<δ) :
      StochasticallyDominated μ (fun N ω => ‖G N ω (η N*(N:ℝ)^δ)‖) (fun _ => 1) := by
    apply (hmeso δ hδ).mono _ (Filter.Eventually.of_forall fun _ => le_rfl)
    filter_upwards [hη,eventually_ge_atTop 1] with N hηN hN
    intro ω
    have hNp : 0<(N:ℝ) := by exact_mod_cast hN
    rw [he N ω _ (mul_pos hηN (Real.rpow_pos_of_pos hNp _)).ne']
  have hh := microscopic_schur_entries_both_signs μ
    (fun N => Fin (Fintype.card κ+1) × Fin N) (fun N => Fin N)
    (fun N ω => minimalSchurBackground p b₀ hb hr B (X N ω))
    (fun N ω => minimalSchurLift p b₀ hb hr B (X N ω))
    (fun N ω => evalMatrix p (X N ω))
    (fun N ω => hp N (X N ω) (hX N ω))
    (fun N ω => minimalSchurBackground_hermitian p hp b₀ hN hb hr ho hs B
      (X N ω) (hX N ω)) E η hη hcomp sign
  apply hh.mono _ (Filter.Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hη] with N hηN
  intro ω
  rw [he N ω (if sign N then η N else -η N) (by cases sign N <;> simp [hηN.ne'])]

end Minimal
end PolynomialWigner
