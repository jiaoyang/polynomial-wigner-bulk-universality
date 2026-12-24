import PolynomialWigner.SupportedCutBounds
import PolynomialWigner.ActualCoefficientJetBounds

/-!
# Actual coefficient derivatives and their physical cut bounds

The supported-word formula is transported through the physical-block algebra
isomorphism. The external direction then closes the trace on two physical
sites, so every mixed derivative is bounded linearly by the four local blocks
of the original regular two-resolvent word.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

namespace SupportedResolventWord
/-- Algebra homomorphisms preserve the exact cut-word representation. -/
theorem map_eval {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (G : Bool → A) (Y : A) (U : Bool → A) (e : SupportedResolventWord) :
    f (eval G Y U e) = eval (fun b => f (G b)) (f Y) (fun b => f (U b)) e := by
  induction e with
  | zero => exact map_zero f
  | single b => rfl
  | regular => rfl
  | add e g he hg => simp only [eval,map_add,he,hg]
  | join b e g he hg => simp only [eval,map_mul,he,hg]
theorem map_eval_algEquiv {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A ≃ₐ[ℂ] B) (G : Bool → A) (Y : A) (U : Bool → A) (e : SupportedResolventWord) :
    f (eval G Y U e) = eval (fun b => f (G b)) (f Y) (fun b => f (U b)) e :=
  map_eval f.toRingHom G Y U e

end SupportedResolventWord

section PhysicalDirections
variable {k N : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- A physical coordinate direction is supported on its two labeled sites. -/
theorem physicalEntryDirection_supported (K : Fin k → A) (a : EntryIndex k N) (b : Bool)
    (i j : Fin N) (hout : i ∉ ({a.2.1.1,a.2.1.2} : Finset (Fin N)) ∨
      j ∉ ({a.2.1.1,a.2.1.2} : Finset (Fin N))) : physicalEntryDirection K a b i j = 0 := by
  have hstd (u v : Fin N) (hu : u ∈ ({a.2.1.1,a.2.1.2} : Finset (Fin N)))
      (hv : v ∈ ({a.2.1.1,a.2.1.2} : Finset (Fin N))) :
      Matrix.stdBasisMatrix u v (K a.1) i j = 0 := by
    rcases hout with hi | hj
    · have hn : u ≠ i := by intro h; subst i; exact hi hu
      simp [Matrix.stdBasisMatrix,hn]
    · have hn : v ≠ j := by intro h; subst j; exact hj hv
      simp [Matrix.stdBasisMatrix,hn]
  have hii := hstd a.2.1.1 a.2.1.1 (by simp) (by simp)
  have hij := hstd a.2.1.1 a.2.1.2 (by simp) (by simp)
  have hji := hstd a.2.1.2 a.2.1.1 (by simp) (by simp)
  unfold physicalEntryDirection
  split_ifs <;> simp [realCoordinate,imaginaryCoordinate,hii,hij,hji]

/-- The block norm of a physical coordinate direction is controlled only by
its fixed internal coefficient. -/
theorem norm_physicalEntryDirection_le (K : Fin k → A) (a : EntryIndex k N) (b : Bool)
    (i j : Fin N) : ‖physicalEntryDirection K a b i j‖ ≤ 2*‖K a.1‖ := by
  have hstd (u v : Fin N) : ‖Matrix.stdBasisMatrix u v (K a.1) i j‖ ≤ ‖K a.1‖ := by
    simp only [Matrix.stdBasisMatrix,Matrix.of_apply]
    split_ifs
    · exact le_rfl
    · simpa using norm_nonneg (K a.1)
  unfold physicalEntryDirection
  split_ifs
  · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (K a.1))
  · exact (hstd _ _).trans (by nlinarith [norm_nonneg (K a.1)])
  · simp only [imaginaryCoordinate,Matrix.smul_apply,Matrix.sub_apply,norm_smul,Complex.norm_I,one_mul]
    exact (norm_sub_le _ _).trans ((add_le_add (hstd _ _) (hstd _ _)).trans_eq (by ring))
  · exact (norm_add_le _ _).trans ((add_le_add (hstd _ _) (hstd _ _)).trans_eq (by ring))

end PhysicalDirections

/-- The normalized physical trace composed with an internal scalar functional. -/
def normalizedPhysicalTraceFunctional {n A : Type*} [Fintype n] [NormedRing A]
    [NormedAlgebra ℂ A] (N : ℕ) (φ : A →L[ℂ] ℂ) : Matrix n n A →ₗ[ℂ] ℂ :=
  (N : ℂ)⁻¹ • φ.toLinearMap.comp (Matrix.traceLinearMap n ℂ A)

@[simp] theorem normalizedPhysicalTraceFunctional_apply {n A : Type*} [Fintype n]
    [NormedRing A] [NormedAlgebra ℂ A] (N : ℕ) (φ : A →L[ℂ] ℂ) (T : Matrix n n A) :
    normalizedPhysicalTraceFunctional N φ T = (N : ℂ)⁻¹ * φ (Matrix.trace T) := rfl

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

/-- The actual normalized entry-coefficient jet in physical-block notation. -/
def physicalCoefficientJet (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (a : EntryIndex k N)
    (b : Bool) (y : OtherEntry a → ℂ) (B : InternalMatrix d)
    (φ : InternalMatrix d →L[ℂ] ℂ) : BivariateSmoothJet :=
  P.hermitianTwoResolventJet p hP zs zt hs ht a y (physicalBlocks.symm (physicalLift B))
    (physicalWordFunctional (normalizedPhysicalTraceFunctional N φ) (physicalEntryDirection P.K a b))

/-- Every actual mixed coefficient derivative is an exact supported word in
physical blocks, retaining the original `N⁻¹` trace normalization. -/
theorem physicalCoefficientJet_supported (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (a : EntryIndex k N)
    (b : Bool) (y : OtherEntry a → ℂ) (B : InternalMatrix d)
    (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ) (x : ℂ) :
    let X := hermitianMatricesFromEntries (replaceEntry a x y)
    let G := fun s : Bool => P.physicalResolvent (if s then zt else zs) X
    let Y := P.physicalTwoResolvent zs zt X B
    let U := fun c : Bool => physicalEntryDirection P.K a c
    (P.physicalCoefficientJet p hP zs zt hs ht a b y B φ).value q x.re x.im =
      (N : ℂ)⁻¹ * φ (Matrix.trace (U b * SupportedResolventWord.eval G Y U
        (SupportedResolventWord.mixedRegular q))) := by
  rw [physicalCoefficientJet,P.hermitianTwoResolventJet_supported,physicalWordFunctional_apply,
    normalizedPhysicalTraceFunctional_apply,SupportedResolventWord.map_eval_algEquiv physicalBlocks]
  have hu (c : Bool) : physicalBlocks (P.entryLinearPart
      (if c then hermitianImaginaryDirection a else hermitianRealDirection a)) =
        physicalEntryDirection P.K a c := by
    cases c
    · exact P.physicalBlocks_hermitianRealDirection a
    · exact P.physicalBlocks_hermitianImaginaryDirection a
  simp only [map_mul,AlgEquiv.apply_symm_apply,hu,physicalResolvent,physicalTwoResolvent,
    Bool.false_eq_true,if_false,if_true]

/-- The derivative constant depends on fixed block bounds and derivative
order, but not on physical dimension or the selected sites. -/
def coefficientCutConstant (M K P₀ : ℝ) (q : ℕ × ℕ) : ℝ :=
  4*P₀*(2*K)*SupportedResolventWord.boundConstant M (8*K)
    (SupportedResolventWord.mixedRegular q)

theorem coefficientCutConstant_nonneg (M K P₀ : ℝ) (q : ℕ × ℕ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P₀) : 0 ≤ coefficientCutConstant M K P₀ q := by
  unfold coefficientCutConstant
  have hb := SupportedResolventWord.boundConstant_nonneg M (8*K) hM (by positivity)
    (SupportedResolventWord.mixedRegular q)
  positivity

/-- The all-order local cut estimate for an actual coefficient derivative.
The right side contains only the four physical blocks of the original
regular two-resolvent word; no derivative bound is an input. -/
theorem physicalCoefficientJet_local_cut_bound (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (a : EntryIndex k N)
    (b : Bool) (y : OtherEntry a → ℂ) (B : InternalMatrix d)
    (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ) (x : ℂ)
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKa : ‖P.K a.1‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries (replaceEntry a x y)) i j‖ ≤ M) :
    ‖(P.physicalCoefficientJet p hP zs zt hs ht a b y B φ).value q x.re x.im‖ ≤
      ((N : ℝ)⁻¹ * coefficientCutConstant M K ‖φ‖ q) *
        twoSiteBlockNorm (P.physicalTwoResolvent zs zt
          (hermitianMatricesFromEntries (replaceEntry a x y)) B) a.2.1.1 a.2.1.2 := by
  let S : Finset (Fin N) := {a.2.1.1,a.2.1.2}
  let Y := P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries (replaceEntry a x y)) B
  let Z := twoSiteBlockNorm Y a.2.1.1 a.2.1.2
  have hZ : 0 ≤ Z := twoSiteBlockNorm_nonneg _ _ _
  have hY : ∀ i ∈ S, ∀ j ∈ S, ‖Y i j‖ ≤ Z := by
    intro i hi j hj
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      dsimp only [Z,twoSiteBlockNorm] <;>
      nlinarith [norm_nonneg (Y a.2.1.1 a.2.1.1),norm_nonneg (Y a.2.1.1 a.2.1.2),
        norm_nonneg (Y a.2.1.2 a.2.1.1),norm_nonneg (Y a.2.1.2 a.2.1.2)]
  have hU (c : Bool) (i j : Fin N) : ‖physicalEntryDirection P.K a c i j‖ ≤ 2*K :=
    (norm_physicalEntryDirection_le P.K a c i j).trans (mul_le_mul_of_nonneg_left hKa (by norm_num))
  have hc : (S.card : ℝ) ≤ 2 := by
    have hh : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast hh
  have hc0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hc2 : (S.card : ℝ)^2 ≤ 4 := by nlinarith
  have hbc := SupportedResolventWord.boundConstant_mono M ((S.card : ℝ)^2*(2*K)) M (8*K)
    hM (by positivity) le_rfl (by nlinarith [mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 2*K by positivity)])
    (SupportedResolventWord.mixedRegular q)
  rw [P.physicalCoefficientJet_supported]
  apply (norm_normalized_supported_mixed_trace_le φ q _ Y (physicalEntryDirection P.K a b)
    (fun c => physicalEntryDirection P.K a c) S N M (2*K) (2*K) Z hM (by positivity)
    (by positivity) hZ (fun c i _ j _ => hG c i j) hY
    (fun c i j hij => physicalEntryDirection_supported P.K a c i j hij) hU
    (physicalEntryDirection_supported P.K a b) (hU b)).trans
  dsimp only [coefficientCutConstant]
  apply mul_le_mul_of_nonneg_right _ hZ
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 (norm_nonneg φ)) (by positivity))
    hbc (SupportedResolventWord.boundConstant_nonneg _ _ hM (by positivity) _)
    (by positivity)

end Pencil
end PolynomialWigner
