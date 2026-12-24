import PolynomialWigner.DeletedAtomMoments
import PolynomialWigner.UniformMinimalInverseGrowth

/-! Uniform spectral-family rough moments for the original minimal pencil.
No inverse-growth or integrability assumption remains in these endpoints. -/
noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local instance uniformMinimalAtomMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
local instance uniformMinimalAtomMatrixBorelSpace {m n : Type*} [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem Pencil.constant_norm_le {d : ℕ} (P : Pencil k d) (z : ℂ) (R : ℝ)
    (hz : ‖z‖ ≤ R) : ‖P.constant z‖ ≤ ‖P.K₀‖ + R*‖distinguished d‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) _

theorem polynomialMinimalPencil_uniform_atom_growth
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (a : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ m : ℕ, ∀ N : ℕ, 0 < N → ∀ z : ℂ, z.im ≠ 0 →
      |z.im|⁻¹ ≤ (N:ℝ)^a → ‖z‖ ≤ R → ∀ (x : EntryIndex k N → ℂ) (b : FluctuationWord.Atom (Fin N)),
      ‖FluctuationWord.coordinateAtom (polynomialMinimalPencil p hp b₀ hb hr hs B) z b x‖ ≤
        A * scaledEntryEnvelope N x ^ m := by
  let P := polynomialMinimalPencil p hp b₀ hb hr hs B
  obtain ⟨C, hC, m, hG⟩ := polynomialMinimalPencil_uniform_inverse_spectral_growth
    p hp b₀ hNil hb hr ho hs B a
  let Z := ‖P.K₀‖ + R*‖distinguished (Fintype.card κ)‖
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨FluctuationWord.atomGrowthConstant P C Z,
    FluctuationWord.atomGrowthConstant_nonneg P hC hZ, m+4, ?_⟩
  intro N hN z hz him hzr x b
  simpa only [zero_add] using FluctuationWord.coordinateAtom_growth_of_inverse_bound
    P (polynomialMinimalPencil_realizes p hp b₀ hNil hb hr ho hs B)
    z hz hN C Z hC hZ m 0 (hG N hN z hz him)
    (by simpa using P.constant_norm_le z R hzr) x b

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- All atom moments grow at most polynomially, uniformly over the spectral
strip and every deleted set. This uses only the original Wigner assumptions
and the actual minimal realization data. -/
theorem minimal_uniform_atom_rough_moments
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (a : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ m : ℕ, ∀ q N : ℕ, 0 < N → ∀ z : ℂ,
      z.im ≠ 0 → |z.im|⁻¹ ≤ (N:ℝ)^a → ‖z‖ ≤ R →
      ∀ b : FluctuationWord.Atom (Fin N),
      Integrable (fun ω => ‖FluctuationWord.coordinateAtom
        (polynomialMinimalPencil p hp b₀ hb hr hs B) z b (W.entryTuple N ω)‖^q) μ ∧
      (∫ ω, ‖FluctuationWord.coordinateAtom (polynomialMinimalPencil p hp b₀ hb hr hs B)
        z b (W.entryTuple N ω)‖^q ∂μ) ≤
        (A^q*(((k:ℝ)+1)^(m*q)*(1+(k:ℝ)*W.entryMomentConstant (m*q))))*
          (N:ℝ)^(3*(m*q)+2) := by
  obtain ⟨A, hA, m, hbnd⟩ := polynomialMinimalPencil_uniform_atom_growth
    p hp b₀ hNil hb hr ho hs B a R hR
  refine ⟨A, hA, m, ?_⟩
  intro q N hN z hz him hzr b
  exact W.tuple_norm_moment_of_scaledEnvelope_bound N hN _
    (FluctuationWord.measurable_coordinateAtom _ z b) A hA m
    (fun x => hbnd N hN z hz him hzr x b) q

end WignerInput
end PolynomialWigner
