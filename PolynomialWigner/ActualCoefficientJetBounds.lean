import PolynomialWigner.ActualResolventJetBounds

/-! Bounds for the actual entry coefficient observables in the moment identity. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The normalized projected trace with the actual entry direction inserted. -/
def projectedCoordinateTrace {d N : ℕ} (D : InternalMatrix d)
    (U : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) :
    Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ :=
  (projectedPhysicalTrace (N : ℂ)⁻¹ D).comp
    ((LinearMap.mulLeft ℝ U).toContinuousLinearMap)

@[simp] theorem projectedCoordinateTrace_apply {d N : ℕ} (D : InternalMatrix d)
    (U T : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) :
    projectedCoordinateTrace D U T = projectedPhysicalTrace (N : ℂ)⁻¹ D (U*T) := rfl

namespace Pencil
variable {k d N : ℕ} (L : Pencil k d)

/-- An inserted entry direction increases the deterministic constant only;
it does not introduce an additional power of the physical dimension. -/
theorem projectedCoordinateTrace_entry_bound (D : InternalMatrix d)
    (a : EntryIndex k N) (b : Bool) (K : ℝ) (hK : 0 ≤ K) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖L.K r i j‖ ≤ K)
    (T : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (A : ℝ) (hA : 0 ≤ A) (hT : ∀ i j, ‖T i j‖ ≤ A) :
    ‖projectedCoordinateTrace D (L.actualHermitianDirections a b) T‖ ≤
      ((∑ i, ∑ j, ‖D i j‖) * (((2*(d+1) : ℕ) : ℝ)^2*(2*K)))*A := by
  have hI : ∀ i j : Fin (d+1) × Fin N,
      ‖(1 : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) i j‖ ≤ 1 := by
    intro i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  have hU : ∀ i j, ‖L.actualHermitianDirections a b i j‖ ≤ 2*K := by
    intro i j
    exact (L.actualHermitianDirections_entry_le a b i j).trans
      (mul_le_mul_of_nonneg_left (hKentries a.1 i.1 j.1) (by norm_num))
  have hUT : ∀ i j, ‖(L.actualHermitianDirections a b*T) i j‖ ≤
      (((2*(d+1) : ℕ) : ℝ)^2*(2*K))*A := by
    intro i j
    have hb := norm_supported_sandwich_entry_le 1 (L.actualHermitianDirections a b) T
      (actualEntrySupport (d := d) a) (L.actualHermitianDirections_supported a b)
      1 (2*K) A zero_le_one (by positivity) hA hI hU hT i j
    simp only [one_mul,mul_one] at hb
    apply hb.trans
    have hc : ((actualEntrySupport (d := d) a).card : ℝ) ≤ (2*(d+1) : ℕ) := by
      exact_mod_cast actualEntrySupport_card_le (d := d) a
    gcongr
  rw [projectedCoordinateTrace_apply]
  exact (projectedPhysicalTrace_entry_bound N hN D _ _ (by positivity) hUT).trans_eq (by ring)

/-- Every mixed derivative of the actual coefficient trace `tr(D U G_s B G_t)/N`
has the same dimension growth exponent as the uninserted projected trace. -/
theorem hermitian_coefficient_jet_bound
    (p : NCPolynomial k) (hL : L.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (b : Bool) (y₀ : OtherEntry a → ℂ) (B D : InternalMatrix d)
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖L.K r i j‖ ≤ K) (q : ℕ × ℕ) (x y : ℝ)
    (hG : ∀ (s : Bool) i j,
      ‖((L.evaluate (if s then zt else zs)
        (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩ : ℂ) y₀)))⁻¹) i j‖ ≤ M) :
    ‖(L.hermitianTwoResolventJet p hL zs zt hs ht a y₀
      (physicalBlocks.symm (physicalLift B))
      (projectedCoordinateTrace D (L.actualHermitianDirections a b))).value q x y‖ ≤
        actualWordJetConstant (d := d) M K (∑ i, ∑ j, ‖B i j‖)
          ((∑ i, ∑ j, ‖D i j‖) * (((2*(d+1) : ℕ) : ℝ)^2*(2*K))) q * N := by
  exact L.hermitian_word_jet_bound p hL zs zt hs ht a y₀ B _ M K _ hM hK
    (by positivity) hN
    (fun T A hA hT => L.projectedCoordinateTrace_entry_bound D a b K hK hN hKentries T A hA hT)
    hKentries q x y hG

end Pencil
end PolynomialWigner
