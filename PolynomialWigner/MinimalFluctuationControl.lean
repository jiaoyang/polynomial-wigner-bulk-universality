import PolynomialWigner.UniformCenteredFactorMoments
import PolynomialWigner.UniformMinimalAtomMoments
import PolynomialWigner.MinimalSharpOrdinaryLaw

/-! All analytic and probabilistic inputs to fluctuation-factor moments are
constructed for the same canonical minimal pencil from original Wigner data. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open FluctuationWord
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

structure FluctuationAnalyticControl (W : WignerInput k β Ω μ) (P : Pencil k d)
    (D : DysonData P) (E : ℝ) where
  width : ℝ
  width_pos : 0 < width
  inverseBound : ℝ
  inverseBound_pos : 0 < inverseBound
  atomConstant : ℝ
  atomConstant_nonneg : 0 ≤ atomConstant
  atomPower : ℕ
  minorLaw : FiniteMinorOrdinaryLaw W P D E width inverseBound
  inverse_bound : ∀z : ℂ,|z.re-E| ≤ width → 0 < |z.im| → |z.im| ≤ 1 → ‖(D.M z)⁻¹‖ ≤ inverseBound
  atom_bound : ∀N : ℕ,∀z : ℂ,|z.re-E| ≤ width → ((N+1:ℕ):ℝ)⁻¹ ≤ |z.im| → |z.im| ≤ 1 → 
    ∀x b,‖coordinateAtom P z b x‖ ≤ atomConstant*scaledEntryEnvelope (N+1) x^atomPower

namespace WignerInput
variable (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem minimal_fluctuation_analytic_control
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (E : ℝ)
    (hR : ConditionR (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData E) :
    Nonempty (FluctuationAnalyticControl W (polynomialMinimalPencil p hp b₀ hb hr hs B)
      (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData E) := by
  let P := polynomialMinimalPencil p hp b₀ hb hr hs B
  let D := (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData
  have hP : P.Realizes p := polynomialMinimalPencil_realizes p hp b₀ hNil hb hr ho hs B
  obtain ⟨δ,hδ,hsharp⟩ := W.minimal_sharp_ordinary_entrywise_law p hp b₀ hNil hb hr ho hs B E hR
  obtain ⟨R⟩ := conditionR_regularRectangleControl D E hR
    (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).upperHolomorphic
  let w := min δ R.width
  have hw : 0 < w := lt_min hδ R.width_pos
  have hinv : ∀z : ℂ,|z.re-E| ≤ w → 0 < |z.im| → |z.im| ≤ 1 → ‖(D.M z)⁻¹‖ ≤ R.inverseConstant :=
    fun _ hre him hu=>R.inverse_bound_signed (hre.trans (min_le_right _ _)) him hu
  have hminor : FiniteMinorOrdinaryLaw W P D E w R.inverseConstant :=
    (hsharp.mono_width (min_le_left _ _)).finiteMinorOrdinaryLaw hP R.inverseConstant R.inverseConstant_pos.le hinv
  obtain ⟨A,hA,m,hAtom⟩ := polynomialMinimalPencil_uniform_atom_growth p hp b₀ hNil hb hr ho hs B
    1 (|E|+w+1) (by positivity)
  refine ⟨{
    width:=w
    width_pos:=hw
    inverseBound:=R.inverseConstant
    inverseBound_pos:=R.inverseConstant_pos
    atomConstant:=A
    atomConstant_nonneg:=hA
    atomPower:=m
    minorLaw:=hminor
    inverse_bound:=hinv
    atom_bound:=?_ }⟩
  intro N z hre him hu x b
  have hn : (0:ℝ)<(N+1:ℕ) := by positivity
  have hη : 0 < |z.im| := (inv_pos.mpr hn).trans_le him
  have hinvη : |z.im|⁻¹ ≤ ((N+1:ℕ):ℝ)^1 := by
    rw [pow_one,inv_le_comm₀ hη hn]
    exact him
  have hzr : ‖z‖ ≤ |E|+w+1 := by
    have hre' : |z.re| ≤ |E|+w := by
      calc
        |z.re| = |(z.re-E)+E| := by congr 1; ring
        _  ≤  |z.re-E|+|E| := abs_add_le _ _
        _  ≤  _ := by linarith
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  exact hAtom (N+1) (Nat.succ_pos N) z (abs_pos.mp hη) hinvη hzr x b

end WignerInput
end PolynomialWigner
