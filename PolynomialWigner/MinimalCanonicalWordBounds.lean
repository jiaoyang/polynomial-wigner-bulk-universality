import PolynomialWigner.AdjointTraceFamily

/-! The concrete minimal pencil satisfies the full ordinary-word packet
under the original one-resolvent event and bounded input operator norms. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000

 theorem polynomialMinimalPencil_canonical_word_bounds {k N : ℕ} [NeZero N]
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀ r,polynomialMinimalTuple p r b₀=0)
    (hb₀ : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (basis : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (B : ι → InternalMatrix (Fintype.card κ))
    (z : EntryIndex k N → ℂ) (E η R b M : ℝ) (hη : 0<η) (hηone : η≤1)
    (hR : 1≤R) (hb : 0≤b) (hM : 0≤M)
    (hX : ∀ r,L2ActionBound (hermitianMatricesFromEntries z r) R)
    (hB : ∀ i,L2ActionBound (B i) b)
    (hG : ∀ (s:Bool) i j,‖(polynomialMinimalPencil p hp b₀ hb₀ hr hs basis).physicalResolvent
      (schurSignedParameter E η s) (hermitianMatricesFromEntries z) i j‖≤M)
    (j : (Bool × Bool) × ((ι × Bool) × (ι × Bool))) :
    let P := polynomialMinimalPencil p hp b₀ hb₀ hr hs basis
    let a := polynomialBlockL2Constant (minimalSchurBackgroundPolynomial p b₀ hb₀ hr basis) R
    let v := polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb₀ hr basis) R
    let T := schurTraceFamily (adjointClosedMatrices B) E η hη
    RegularWordCutBounds P (T j) z M η
      (regularTraceSize (fun j=>(T j).matrixValue P (hermitianMatricesFromEntries z)))
      ((Fintype.card κ+1:ℝ)*schurRowConstant a v M*b)
      ((Fintype.card κ+1:ℝ)*(schurPairHSConstant (Fintype.card κ) a b v M)^2)
      ((Fintype.card κ+1:ℝ)*schurRowConstant a v M*b*b*schurOperatorConstant a v)
      ((Fintype.card κ+1:ℝ)*(schurPairHSConstant (Fintype.card κ) a b v M*b*schurOperatorConstant a v)^2) := by
  let P := polynomialMinimalPencil p hp b₀ hb₀ hr hs basis
  let X := hermitianMatricesFromEntries z
  let S : P.SchurRepresentation X := polynomialMinimalPencilSchurRepresentation p hp b₀ hNil hb₀ hr ho hs basis X
    (hermitianMatricesFromEntries_hermitian z)
  let a := polynomialBlockL2Constant (minimalSchurBackgroundPolynomial p b₀ hb₀ hr basis) R
  let v := polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb₀ hr basis) R
  have ha : 0≤a := polynomialBlockL2Constant_nonneg _ _
  have hv : 0≤v := polynomialBlockL2Constant_nonneg _ _
  have hD : L2ActionBound S.D a := minimalSchurBackground_l2_bound p b₀ hb₀ hr basis X R hR
    (fun r=>l2OpNorm_le_of_action (X r) R (zero_le_one.trans hR) (hX r))
  have hV : L2ActionBound S.V v := minimalSchurLift_l2_bound p b₀ hb₀ hr basis X R hR
    (fun r=>l2OpNorm_le_of_action (X r) R (zero_le_one.trans hR) (hX r))
  have hdiag : ∀ i,‖((P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) X)⁻¹) i i‖≤M := by
    rintro ⟨u,i⟩
    exact (matrix_entry_le_opNorm (P.physicalResolvent ((E:ℂ)+(η:ℂ)*Complex.I) X i i) u u).trans (hG false i i)
  exact S.canonical_regularWordCutBounds z (Nat.pos_of_ne_zero (NeZero.ne N)) B E η a b v M hη hηone
    ha hb hv hM hD (hD.conjTranspose ha) hV (hV.conjTranspose hv) hB hdiag hG j

end PolynomialWigner
