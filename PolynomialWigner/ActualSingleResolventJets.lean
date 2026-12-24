import PolynomialWigner.SingleResolventJets
import PolynomialWigner.ActualJetMajorants

/-! Certified actual single-resolvent jets and dimension-independent bounds
for all mixed entry derivatives. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

theorem hermitianSingleResolventExpression_valid
    (p : NCPolynomial k) (hP : P.Realizes p) (z : ℂ) (hz : z.im≠0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ) (x y : ℝ) :
    ResolventExpression.valid₂ (P.actualHermitianDirections a false)
      (P.actualHermitianDirections a true) x y
      (.inverse (P.evaluate z (hermitianMatricesFromEntries (replaceEntry a 0 y₀)))) := by
  have hu := P.evaluate_hermitianReplaceEntry_isUnit p hP z hz a (⟨x,y⟩:ℂ) y₀
  rw [P.evaluate_hermitianReplaceEntry z a (⟨x,y⟩:ℂ) y₀] at hu
  exact hu

def hermitianSingleResolventJet
    (p : NCPolynomial k) (hP : P.Realizes p) (z : ℂ) (hz : z.im≠0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ) : BivariateSmoothJet :=
  (ResolventExpression.inverse (P.evaluate z
    (hermitianMatricesFromEntries (replaceEntry a 0 y₀)))).smoothJet
    (P.actualHermitianDirections a false) (P.actualHermitianDirections a true)
    (P.hermitianSingleResolventExpression_valid p hP z hz a y₀) φ

theorem hermitianSingleResolventJet_value
    (p : NCPolynomial k) (hP : P.Realizes p) (z : ℂ) (hz : z.im≠0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ) (x : ℂ) :
    (P.hermitianSingleResolventJet p hP z hz a y₀ φ).value (0,0) x.re x.im=
      φ ((P.evaluate z (hermitianMatricesFromEntries (replaceEntry a x y₀)))⁻¹) := by
  rw [P.evaluate_hermitianReplaceEntry z a x y₀]
  simp only [hermitianSingleResolventJet,ResolventExpression.smoothJet,
    ResolventExpression.mixedDerivative,Function.iterate_zero,Function.id_def,
    ResolventExpression.eval₂,Matrix.nonsing_inv_eq_ringInverse,actualHermitianDirections,
    Bool.false_eq_true,if_false,if_true]

theorem hermitianSingleResolventJet_supported
    (p : NCPolynomial k) (hP : P.Realizes p) (z : ℂ) (hz : z.im≠0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ)
    (q : ℕ × ℕ) (x y : ℝ) :
    (P.hermitianSingleResolventJet p hP z hz a y₀ φ).value q x y=
      φ (SupportedResolventWord.eval
        (fun _ => (P.evaluate z (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩:ℂ) y₀)))⁻¹)
        0 (P.actualHermitianDirections a) (SupportedResolventWord.mixedSingle q)) := by
  have hh := SupportedResolventWord.inverse_single_jet_eq_supported
    (P.evaluate z (hermitianMatricesFromEntries (replaceEntry a 0 y₀)))
    (P.actualHermitianDirections a)
    (P.hermitianSingleResolventExpression_valid p hP z hz a y₀)
    φ (P.hermitianSingleResolventJet p hP z hz a y₀ φ) (fun _ _ => rfl) q x y
  rw [P.evaluate_hermitianReplaceEntry z a (⟨x,y⟩:ℂ) y₀]
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using hh

/-- All derivative-order costs are in the finite supported word. The constant
uses only fixed internal dimension, fixed coefficients, and the entry bound. -/
theorem hermitianSingleResolventJet_bound
    (p : NCPolynomial k) (hP : P.Realizes p) (z : ℂ) (hz : z.im≠0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ)
    (M K C : ℝ) (hM : 0≤M) (hK : 0≤K) (hC : 0≤C)
    (hφ : ∀ T A, 0≤A → (∀ i j, ‖T i j‖≤A) → ‖φ T‖≤C*A)
    (hKentries : ∀ r i j, ‖P.K r i j‖≤K) (q : ℕ × ℕ) (x y : ℝ)
    (hG : ∀ i j, ‖((P.evaluate z
      (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩:ℂ) y₀)))⁻¹) i j‖≤M) :
    ‖(P.hermitianSingleResolventJet p hP z hz a y₀ φ).value q x y‖≤
      C*SupportedResolventWord.boundConstant M (((2*(d+1):ℕ):ℝ)^2*(2*K))
        (SupportedResolventWord.mixedSingle q) := by
  let G := (P.evaluate z (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩:ℂ) y₀)))⁻¹
  let U := P.actualHermitianDirections a
  let S := actualEntrySupport (d:=d) a
  have hUb (b : Bool) (i j : Fin (d+1) × Fin N) : ‖U b i j‖≤2*K :=
    (P.actualHermitianDirections_entry_le a b i j).trans
      (mul_le_mul_of_nonneg_left (hKentries a.1 i.1 j.1) (by norm_num))
  have hcard : (S.card:ℝ)≤((2*(d+1):ℕ):ℝ) := by
    exact_mod_cast actualEntrySupport_card_le (d:=d) a
  have hb (i j : Fin (d+1) × Fin N) := SupportedResolventWord.norm_eval_entry_le
    (SupportedResolventWord.mixedSingle q) (fun _ => G) 0 U S M (2*K) 1 hM (by positivity)
    le_rfl (fun _ i j => hG i j) (fun _ _ => by simp)
    (P.actualHermitianDirections_supported a) hUb i j
  simp only [one_pow,mul_one] at hb
  have hm := SupportedResolventWord.boundConstant_mono M ((S.card:ℝ)^2*(2*K))
    M (((2*(d+1):ℕ):ℝ)^2*(2*K)) hM (by positivity) le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity))
    (SupportedResolventWord.mixedSingle q)
  rw [P.hermitianSingleResolventJet_supported p hP z hz a y₀ φ q x y]
  apply hφ _ _ (SupportedResolventWord.boundConstant_nonneg _ _ hM (by positivity) _)
  intro i j
  exact (hb i j).trans hm

end Pencil
end PolynomialWigner
