import PolynomialWigner.JetBudgetUniformity
import PolynomialWigner.CompactJetMajorant
import PolynomialWigner.ActualMomentJets
import PolynomialWigner.ActualZeroEntryEvent

/-! Concrete high-moment derivative bounds from single-resolvent good events. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The numerical Taylor constant depends on fixed internal bounds and the
finite test shape, never the entry, frozen tuple, or physical dimension. -/
def actualMomentMajorantConstant {d : ℕ} (M K CB P : ℝ) (n m L : ℕ) : ℝ :=
  SmoothTestExpression.derivativeBudget (actualWordJetConstant (d := d) M K CB P)
    (SmoothTestExpression.momentTemplate n m) L

theorem actualMomentMajorantConstant_nonneg {d : ℕ} (M K CB P : ℝ) (n m L : ℕ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P) :
    0 ≤ actualMomentMajorantConstant (d := d) M K CB P n m L :=
  SmoothTestExpression.derivativeBudget_nonneg _
    (fun q => actualWordJetConstant_nonneg M K CB P q hM hK hP) _ _

/-- Every genuine derivative of the actual entry moment has a dimension
exponent depending only on moment order, including the coefficient trace. -/
theorem actualEntryMomentDerivative_bound {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (m : ℕ)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ)
    (M K CB P₀ : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hP₀ : 0 ≤ P₀) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional φ (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hG : ∀ S ∈ T::l, ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤ M)
    (q : ℕ × ℕ) :
    ‖actualEntryMomentDerivative P p hP T l m φ v q z‖ ≤
      SmoothTestExpression.jetBoundConstant (fun _ => actualWordJetConstant (d := d) M K CB P₀)
        (SmoothTestExpression.mixedDerivative (SmoothTestExpression.momentTemplate l.length m) q) *
          (N : ℝ)^(2*m+2) := by
  let y₀ : OtherEntry v.1 → ℂ := fun j => z j
  let Phi := P.hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht v.1 y₀
    (physicalBlocks.symm (physicalLift T.Ba))
    (physicalWordFunctional φ (physicalEntryDirection P.K v.1 v.2))
  let F := T.jet P p hP v.1 y₀
  let jets := l.map (fun S => S.jet P p hP v.1 y₀)
  have hrep : replaceEntry v.1 (⟨(z v.1).re,(z v.1).im⟩ : ℂ) y₀ = z := by
    exact replaceEntry_original (fun j z => z j) v.1 z
  have hg (S : TwoResolventTraceData d) (hS : S ∈ T::l) :
      ∀ (b : Bool) i j, ‖((P.evaluate (if b then S.zt else S.zs)
        (hermitianMatricesFromEntries (replaceEntry v.1
          (⟨(z v.1).re,(z v.1).im⟩ : ℂ) y₀)))⁻¹) i j‖ ≤ M := by
    simpa only [hrep] using hG S hS
  have ht (S : TwoResolventTraceData d) (hS : S ∈ T::l) (q : ℕ × ℕ) :
      ‖(S.jet P p hP v.1 y₀).value q (z v.1).re (z v.1).im‖ ≤
        actualWordJetConstant (d := d) M K CB P₀ q*N := by
    have hh := P.hermitian_word_jet_bound p hP S.zs S.zt S.hs S.ht v.1 y₀ S.Ba
      (projectedPhysicalTrace (N : ℂ)⁻¹ S.Bb) M K P₀ hM hK hP₀ hN
      (fun U A hA hU => (projectedPhysicalTrace_entry_bound N hN S.Bb U A hA hU).trans
        (mul_le_mul_of_nonneg_right (hD S hS) hA)) hKentries q _ _ (hg S hS)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (actualWordJetConstant_mono M K _ CB P₀ P₀ q hM hK hP₀ (hB S hS) le_rfl)
      (Nat.cast_nonneg N))
  have hPhi (q : ℕ × ℕ) : ‖Phi.value q (z v.1).re (z v.1).im‖ ≤
      actualWordJetConstant (d := d) M K CB P₀ q*N := by
    have hh := P.hermitian_word_jet_bound p hP T.zs T.zt T.hs T.ht v.1 y₀ T.Ba
      _ M K P₀ hM hK hP₀ hN hφ hKentries q _ _ (hg T (by simp))
    exact hh.trans (mul_le_mul_of_nonneg_right
      (actualWordJetConstant_mono M K _ CB P₀ P₀ q hM hK hP₀ (hB T (by simp)) le_rfl)
      (Nat.cast_nonneg N))
  let e : SmoothTestExpression := .mul (.atom Phi (0,0)) (.highMomentTest F jets m)
  have he : actualEntryMomentDerivative P p hP T l m φ v q z =
      e.smoothJet.value q (z v.1).re (z v.1).im := by
    apply BivariateSmoothJet.value_eq_of_zero_eq
    intro x y
    rfl
  rw [he]
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb := SmoothTestExpression.moment_smoothJet_bound
    (actualWordJetConstant (d := d) M K CB P₀)
    (fun q => actualWordJetConstant_nonneg M K CB P₀ q hM hK hP₀)
    Phi F jets m N (z v.1).re (z v.1).im hn hPhi (ht T (by simp))
    (by intro G hG; obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hG; exact ht S (by simp [hS])) q
  simpa only [jets,List.length_map] using hb

/-- The canonical compact Taylor majorant has a fixed `N^(2m+2)` good-event
bound. Its constant is independent of every frozen entry configuration. -/
theorem actualEntryMomentMajorant_bound {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (m L : ℕ)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ)
    (M K CB P₀ : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hP₀ : 0 ≤ P₀) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional φ (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hG : ∀ t ∈ entryUnitSquare, ∀ S ∈ T::l, ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs)
        (hermitianMatricesFromEntries (contractEntry v.1 z t)))⁻¹) i j‖ ≤ M) :
    entryJetMajorant (actualEntryMomentDerivative P p hP T l m φ v) v.1 L z ≤
      actualMomentMajorantConstant (d := d) M K CB P₀ l.length m L * (N : ℝ)^(2*m+2) := by
  apply (entryJetMajorant_le _ v.1 L z
    (fun q => SmoothTestExpression.jetBoundConstant (fun _ => actualWordJetConstant (d := d) M K CB P₀)
      (SmoothTestExpression.mixedDerivative (SmoothTestExpression.momentTemplate l.length m) q) *
        (N : ℝ)^(2*m+2)) ?_).trans_eq
  · simp only [actualMomentMajorantConstant,SmoothTestExpression.derivativeBudget,Finset.sum_mul]
  · intro q hq t ht
    exact actualEntryMomentDerivative_bound P p hP T l m φ v (contractEntry v.1 z t)
      M K CB P₀ hM hK hP₀ hN hKentries hB hD hφ (hG t ht) q

/-- The concrete normalized trace functional in physical block coordinates. -/
def physicalProjectedTraceLinearMap {d N : ℕ} (D : InternalMatrix d) :
    Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ :=
  ((Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ).comp (LinearMap.mulLeft ℂ D)).comp
    ((N : ℂ)⁻¹ • Matrix.traceLinearMap (Fin N) ℂ (InternalMatrix d))

theorem physicalWordFunctional_projected_eq {k d N : ℕ} (P : Pencil k d)
    (D : InternalMatrix d) (v : EntryIndex k N × Bool)
    (U : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) :
    physicalWordFunctional (physicalProjectedTraceLinearMap D)
      (physicalEntryDirection P.K v.1 v.2) U =
        projectedCoordinateTrace D (P.actualHermitianDirections v.1 v.2) U := by
  rw [projectedCoordinateTrace_apply,projectedPhysicalTrace_apply,map_mul,
    P.physicalBlocks_actualHermitianDirections]
  rfl

/-- The actual normalized coefficient functional has a fixed internal
constant, so the scalar-functional premise in the moment bound is explicit. -/
theorem physicalWordFunctional_projected_bound {k d N : ℕ} (P : Pencil k d)
    (D : InternalMatrix d) (v : EntryIndex k N × Bool)
    (K : ℝ) (hK : 0 ≤ K) (hN : 0 < N) (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (U : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (A : ℝ) (hA : 0 ≤ A) (hU : ∀ i j, ‖U i j‖ ≤ A) :
    ‖physicalWordFunctional (physicalProjectedTraceLinearMap D)
      (physicalEntryDirection P.K v.1 v.2) U‖ ≤
        ((∑ i, ∑ j, ‖D i j‖)*(((2*(d+1) : ℕ) : ℝ)^2*(2*K)))*A := by
  rw [physicalWordFunctional_projected_eq]
  exact P.projectedCoordinateTrace_entry_bound D v.1 v.2 K hK hN hKentries U A hA hU

/-- A zero-entry one-resolvent good event and a small actual entry imply
the canonical high-moment majorant bound on the whole replacement square. -/
theorem actualEntryMomentMajorant_bound_of_zero {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (m L : ℕ)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ)
    (M K CB P₀ ρ : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hP₀ : 0 ≤ P₀) (hρ : 0 ≤ ρ) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional φ (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hG : ∀ S ∈ T::l, ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs)
        (hermitianMatricesFromEntries (replaceEntry v.1 0 (fun j : OtherEntry v.1 => z j))))⁻¹) i j‖ ≤ M)
    (hz : ‖z v.1‖ ≤ ρ)
    (hsmall : (((2*(d+1) : ℕ) : ℝ)^2)*M*(4*K*ρ) ≤ 1/2)
    (hcorrection : 2*(((2*(d+1) : ℕ) : ℝ)^3)*M*(4*K*ρ) ≤ 1) :
    entryJetMajorant (actualEntryMomentDerivative P p hP T l m φ v) v.1 L z ≤
      actualMomentMajorantConstant (d := d) (2*M) K CB P₀ l.length m L * (N : ℝ)^(2*m+2) := by
  apply actualEntryMomentMajorant_bound P p hP T l m L φ v z
    (2*M) K CB P₀ (by positivity) hK hP₀ hN hKentries hB hD hφ
  intro t ht S hS b i j
  let x : ℂ := ⟨t.1*(z v.1).re,t.2*(z v.1).im⟩
  have hx : ‖x‖ ≤ ρ := (complex_contract_norm_le (z v.1) t ht).trans hz
  have he : contractEntry v.1 z t = replaceEntry v.1 x (fun j : OtherEntry v.1 => z j) := by
    funext j
    by_cases h : j=v.1 <;> simp [contractEntry,replaceEntry,h,x]
  rw [he]
  apply P.hermitian_replacement_disk_bound p hP (if b then S.zt else S.zs)
    (by cases b <;> first | exact S.hs | exact S.ht) v.1 _ M K ρ hM hK hρ hN
    hKentries (hG S hS b) hsmall hcorrection x hx i j

end PolynomialWigner
