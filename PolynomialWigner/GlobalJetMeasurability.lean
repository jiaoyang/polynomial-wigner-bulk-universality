import PolynomialWigner.HermitianEntryJets
import PolynomialWigner.SupportedResolventJets

/-!
# Continuity of the global entry-resolvent derivatives

Every derivative is evaluated as a finite supported word in actual inverse
pencils. Hermitian reconstruction makes these pencils invertible at every
coordinate tuple, so all orders are continuous, hence measurable, on the
full coordinate space.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Projection to real diagonal coordinates is continuous. -/
theorem continuous_hermitianEntryProjection {k N : ℕ} :
    Continuous (hermitianEntryProjection (k := k) (N := N)) := by
  apply continuous_pi
  intro a
  by_cases h : a.2.1.1 = a.2.1.2
  · simpa only [hermitianEntryProjection,if_pos h] using
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply a))
  · simpa only [hermitianEntryProjection,if_neg h] using continuous_apply a

/-- Hermitian matrix reconstruction is continuous in all independent entries. -/
theorem continuous_hermitianMatricesFromEntries {k N : ℕ} :
    Continuous (hermitianMatricesFromEntries (k := k) (N := N)) := by
  apply continuous_pi
  intro r
  apply continuous_matrix
  intro i j
  by_cases h : i ≤ j
  · simpa only [hermitianMatricesFromEntries,matricesFromEntries,dif_pos h] using
      (continuous_apply (r,⟨(i,j),h⟩)).comp continuous_hermitianEntryProjection
  · simpa only [hermitianMatricesFromEntries,matricesFromEntries,dif_neg h,Complex.star_def] using
      Complex.continuous_conj.comp ((continuous_apply (r,⟨(j,i),le_of_not_ge h⟩)).comp
        continuous_hermitianEntryProjection)

namespace SupportedResolventWord
/-- Supported words are finite sums and products of their continuous inputs. -/
theorem continuous_eval {Z A : Type*} [TopologicalSpace Z] [TopologicalSpace A]
    [Zero A] [Add A] [Mul A] [ContinuousAdd A] [ContinuousMul A]
    (e : SupportedResolventWord) (G : Bool → Z → A) (Y : Z → A) (U : Bool → A)
    (hG : ∀ s, Continuous (G s)) (hY : Continuous Y) :
    Continuous (fun z => eval (fun s => G s z) (Y z) U e) := by
  induction e with
  | zero => exact continuous_const
  | single s => exact hG s
  | regular => exact hY
  | add e f he hf => exact he.add hf
  | join b e f he hf => exact (he.mul continuous_const).mul hf
end SupportedResolventWord

namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

/-- The globally Hermitian evaluated pencil is continuous in its entries. -/
theorem continuous_evaluate_hermitian (z : ℂ) :
    Continuous (fun x : EntryIndex k N → ℂ => P.evaluate z (hermitianMatricesFromEntries x)) := by
  apply continuous_matrix
  intro ai bj
  apply Continuous.sub continuous_const
  apply continuous_finset_sum
  intro r hr
  apply Continuous.mul continuous_const
  exact (((continuous_apply r).comp continuous_hermitianMatricesFromEntries).matrix_elem ai.2 bj.2)

/-- The actual generalized resolvent is continuous on the entire global
Hermitian extension, with no inverse or measurability premise. -/
theorem continuous_inverse_evaluate_hermitian (p : NCPolynomial k) (hP : P.Realizes p)
    (z : ℂ) (hz : z.im ≠ 0) :
    Continuous (fun x : EntryIndex k N → ℂ => (P.evaluate z (hermitianMatricesFromEntries x))⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hu : IsUnit (P.evaluate z (hermitianMatricesFromEntries x)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr ((hP N _ z (hermitianMatricesFromEntries_hermitian x) hz).1)
  obtain ⟨u,hu⟩ := hu
  have hi := NormedRing.inverse_continuousAt u
  rw [hu] at hi
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using
    hi.comp (f := fun t : EntryIndex k N → ℂ => P.evaluate z (hermitianMatricesFromEntries t))
      (x := x) (P.continuous_evaluate_hermitian z).continuousAt

/-- Exact supported-word formula for the globally defined resolvent jet. -/
theorem hermitianTwoResolventJet_supported
    (p : NCPolynomial k) (hP : P.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ)
    (q : ℕ × ℕ) (x : ℂ) :
    let G := fun b : Bool =>
      (P.evaluate (if b then zt else zs) (hermitianMatricesFromEntries (replaceEntry a x y)))⁻¹
    let U := fun b : Bool => P.entryLinearPart
      (if b then hermitianImaginaryDirection a else hermitianRealDirection a)
    (P.hermitianTwoResolventJet p hP zs zt hs ht a y B φ).value q x.re x.im =
      φ (SupportedResolventWord.eval G (G false * B * G true) U
        (SupportedResolventWord.mixedRegular q)) := by
  let Ls := P.evaluate zs (hermitianMatricesFromEntries (replaceEntry a 0 y))
  let Lt := P.evaluate zt (hermitianMatricesFromEntries (replaceEntry a 0 y))
  let U := fun b : Bool => P.entryLinearPart
    (if b then hermitianImaginaryDirection a else hermitianRealDirection a)
  have hu : ∀ (s t : ℝ) (b : Bool), IsUnit ((if b then Lt else Ls)-s•U false-t•U true) := by
    intro s t b
    have hv := P.hermitianTwoResolventExpression_valid p hP zs zt hs ht a y B s t
    cases b
    · exact hv.1.1
    · exact hv.2
  have hzero : ∀ s t, (P.hermitianTwoResolventJet p hP zs zt hs ht a y B φ).value (0,0) s t =
      φ (SupportedResolventWord.regularPair Ls Lt B U s t) := by intro s t; rfl
  rw [SupportedResolventWord.inverse_pencil_jet_eq_supported Ls Lt B U hu φ _ hzero q x.re x.im]
  have hg (b : Bool) : SupportedResolventWord.inversePair Ls Lt U b x.re x.im =
      (P.evaluate (if b then zt else zs) (hermitianMatricesFromEntries (replaceEntry a x y)))⁻¹ := by
    rw [P.evaluate_hermitianReplaceEntry (if b then zt else zs) a x y]
    cases b <;> simp only [SupportedResolventWord.inversePair,Ls,Lt,U,
      Bool.false_eq_true,if_false,if_true,Matrix.nonsing_inv_eq_ringInverse]
  simp only [SupportedResolventWord.regularPair,hg]
  rfl

/-- Every derivative order, evaluated at its original full tuple, is continuous. -/
theorem continuous_hermitianTwoResolventJet
    (p : NCPolynomial k) (hP : P.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ) (q : ℕ × ℕ) :
    Continuous (fun z : EntryIndex k N → ℂ =>
      (P.hermitianTwoResolventJet p hP zs zt hs ht a (fun j => z j) B φ).value q
        (z a).re (z a).im) := by
  have he (z : EntryIndex k N → ℂ) :
      replaceEntry a (z a) (fun j : OtherEntry a => z j) = z :=
    replaceEntry_original (fun j z => z j) a z
  simp_rw [P.hermitianTwoResolventJet_supported,he]
  apply φ.continuous.comp
  apply SupportedResolventWord.continuous_eval
  · intro b
    cases b
    · exact P.continuous_inverse_evaluate_hermitian p hP zs hs
    · exact P.continuous_inverse_evaluate_hermitian p hP zt ht
  · exact ((P.continuous_inverse_evaluate_hermitian p hP zs hs).mul continuous_const).mul
      (P.continuous_inverse_evaluate_hermitian p hP zt ht)

end Pencil
end PolynomialWigner
