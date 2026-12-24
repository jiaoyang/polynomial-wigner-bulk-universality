import PolynomialWigner.CanonicalRegularFamily
import PolynomialWigner.RegularWordEnergyBounds
import PolynomialWigner.SchurOriginalEnergy
import PolynomialWigner.MinimalCanonicalWordBounds

/-! Discharging the energy and cut inputs from the original one-resolvent event. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000

/-- Fixed polynomial Schur factors under a fixed input operator bound.
This interface concerns only the undifferentiated deterministic pencil. -/
def UniformSchurControl {k d : ℕ} (P : Pencil k d) (R a v : ℝ) : Prop :=
  ∀ N : ℕ, 0<N → ∀ X : Fin k → Matrix (Fin N) (Fin N) ℂ,
    (∀ r,(X r).conjTranspose=X r) → (∀ r,L2ActionBound (X r) R) →
    ∃ S : P.SchurRepresentation X, L2ActionBound S.D a ∧ L2ActionBound S.V v

theorem polynomialMinimalPencil_uniformSchurControl {k : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀ r,polynomialMinimalTuple p r b₀=0)
    (hb₀ : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (basis : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (R : ℝ) (hR : 1≤R) :
    UniformSchurControl (polynomialMinimalPencil p hp b₀ hb₀ hr hs basis) R
      (polynomialBlockL2Constant (minimalSchurBackgroundPolynomial p b₀ hb₀ hr basis) R)
      (polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb₀ hr basis) R) := by
  intro N hN X hX hbound
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  refine ⟨polynomialMinimalPencilSchurRepresentation p hp b₀ hNil hb₀ hr ho hs basis X hX,?_,?_⟩
  · exact minimalSchurBackground_l2_bound p b₀ hb₀ hr basis X R hR
      (fun r=>l2OpNorm_le_of_action (X r) R (zero_le_one.trans hR) (hbound r))
  · exact minimalSchurLift_l2_bound p b₀ hb₀ hr basis X R hR
      (fun r=>l2OpNorm_le_of_action (X r) R (zero_le_one.trans hR) (hbound r))

section FiniteNorm
open scoped Matrix.L2OpNorm

theorem exists_finite_l2_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → InternalMatrix d) : ∃ b : ℝ, 0≤b ∧ ∀ i,L2ActionBound (B i) b := by
  classical
  refine ⟨∑ i,‖B i‖,Finset.sum_nonneg (fun i _=>norm_nonneg _),?_⟩
  intro i
  exact (l2ActionBound_opNorm (B i)).mono (norm_nonneg _)
    (Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>norm_nonneg (B j)) (Finset.mem_univ i))
end FiniteNorm

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- All pair, triple and first-cut energies follow from the original single
resolvent event for the actual canonical regular family. -/
theorem canonicalRegularFinFamily_word_bounds {k d N : ℕ} (P : Pencil k d)
    (b : BoundaryData d) (z : EntryIndex k N → ℂ) (hN : 0<N)
    (R a v b₁ M E η : ℝ) (hη : 0<η) (hηone : η≤1)
    (ha : 0≤a) (hv : 0≤v) (hb₁ : 0≤b₁) (hM : 0≤M)
    (hSchur : UniformSchurControl P R a v)
    (hX : ∀ r,L2ActionBound (hermitianMatricesFromEntries z r) R)
    (hB : ∀ i,L2ActionBound (regularCoordinateFamily b i) b₁)
    (hG : ∀ (s:Bool) i j,‖P.physicalResolvent (schurSignedParameter E η s)
      (hermitianMatricesFromEntries z) i j‖≤M)
    (j : Fin (Fintype.card (CanonicalRegularIndex d))) :
    RegularWordCutBounds P (canonicalRegularFinFamily b E η hη j) z M η
      (regularTraceSize (fun j=>(canonicalRegularFinFamily b E η hη j).matrixValue P
        (hermitianMatricesFromEntries z)))
      ((d+1:ℝ)*schurRowConstant a v M*b₁)
      ((d+1:ℝ)*(schurPairHSConstant d a b₁ v M)^2)
      ((d+1:ℝ)*schurRowConstant a v M*b₁*b₁*schurOperatorConstant a v)
      ((d+1:ℝ)*(schurPairHSConstant d a b₁ v M*b₁*schurOperatorConstant a v)^2) := by
  obtain ⟨S,hD,hV⟩ := hSchur N hN (hermitianMatricesFromEntries z)
    (hermitianMatricesFromEntries_hermitian z) hX
  have hdiag : ∀ i,‖((P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) (hermitianMatricesFromEntries z))⁻¹) i i‖≤M := by
    rintro ⟨u,i⟩
    exact (matrix_entry_le_opNorm (P.physicalResolvent ((E:ℂ)+(η:ℂ)*Complex.I)
      (hermitianMatricesFromEntries z) i i) u u).trans (hG false i i)
  rw [canonicalRegularFinFamily_energy]
  exact S.canonical_regularWordCutBounds z hN (regularCoordinateFamily b) E η a b₁ v M hη hηone
    ha hb₁ hv hM hD (hD.conjTranspose ha) hV (hV.conjTranspose hv) hB hdiag hG
    ((Fintype.equivFin (CanonicalRegularIndex d)).symm j)

/-- The same single-resolvent event supplies the one-resolvent energy used
in the exact projected Dyson source. -/
theorem canonical_single_resolvent_energy {k d N : ℕ} (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hN : 0<N)
    (hHerm : ∀ r,(X r).conjTranspose=X r)
    (R a v M E η : ℝ) (hη : 0<η) (hηone : η≤1)
    (ha : 0≤a) (hM : 0≤M) (hSchur : UniformSchurControl P R a v)
    (hX : ∀ r,L2ActionBound (X r) R)
    (hG : ∀ i j,‖P.physicalResolvent (schurSignedParameter E η false) X i j‖≤M)
    (s : Bool) :
    Real.sqrt (physicalBlockEnergy (P.physicalResolvent (schurSignedParameter E η s) X))≤
      ((d+1:ℝ)*Real.sqrt (schurRowConstant a v M))*Real.sqrt N/Real.sqrt η := by
  obtain ⟨S,hD,hV⟩ := hSchur N hN X hHerm hX
  exact S.single_physical_hs_scale E η (if s then -η else η) a v M hη hηone
    (by cases s; exact Or.inl rfl; exact Or.inr rfl) hM (hD.conjTranspose ha) hV hG

end PolynomialWigner
