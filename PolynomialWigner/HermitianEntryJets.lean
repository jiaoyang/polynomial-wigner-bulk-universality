import PolynomialWigner.ActualEntryJets
import PolynomialWigner.ActualCoordinateCovariance
import PolynomialWigner.PhysicalBlocks

/-!
# Everywhere Hermitian entry reconstruction and global resolvent jets

The independent diagonal entries are real. Projecting unused imaginary
coordinates of the diagonal to zero gives an everywhere Hermitian extension
of the original ensemble. Every frozen configuration now has a genuine
bivariate resolvent jet, including diagonal entries, with no exceptional
configuration or off-diagonal restriction in its definition.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- Remove only the unused imaginary coordinates of diagonal entries. -/
def hermitianEntryProjection {k N : ℕ} (z : EntryIndex k N → ℂ) : EntryIndex k N → ℂ :=
  fun a => if a.2.1.1 = a.2.1.2 then ((z a).re : ℂ) else z a

/-- Reconstruct Hermitian matrices from arbitrary complex coordinate tuples. -/
def hermitianMatricesFromEntries {k N : ℕ} (z : EntryIndex k N → ℂ) :
    Fin k → Matrix (Fin N) (Fin N) ℂ := matricesFromEntries (hermitianEntryProjection z)

@[measurability] theorem measurable_hermitianEntryProjection {k N : ℕ} :
    Measurable (hermitianEntryProjection (k := k) (N := N)) := by
  apply measurable_pi_lambda
  intro a
  by_cases h : a.2.1.1 = a.2.1.2
  · simpa only [hermitianEntryProjection,if_pos h] using
      Complex.measurable_ofReal.comp (Complex.continuous_re.measurable.comp (measurable_pi_apply a))
  · simpa only [hermitianEntryProjection,if_neg h] using measurable_pi_apply a

/-- Hermitian symmetry holds for every input tuple. -/
theorem hermitianMatricesFromEntries_hermitian {k N : ℕ} (z : EntryIndex k N → ℂ)
    (r : Fin k) : (hermitianMatricesFromEntries z r).conjTranspose =
      hermitianMatricesFromEntries z r := by
  apply matricesFromEntries_hermitian
  intro r i
  simp [hermitianEntryProjection]

theorem hermitianEntryProjection_add {k N : ℕ} (z w : EntryIndex k N → ℂ) :
    hermitianEntryProjection (z+w) = hermitianEntryProjection z + hermitianEntryProjection w := by
  funext a
  by_cases h : a.2.1.1 = a.2.1.2 <;> simp [hermitianEntryProjection,h]

theorem hermitianEntryProjection_real_smul {k N : ℕ} (t : ℝ) (z : EntryIndex k N → ℂ) :
    hermitianEntryProjection (t • z) = t • hermitianEntryProjection z := by
  funext a
  by_cases h : a.2.1.1 = a.2.1.2 <;>
    simp [hermitianEntryProjection,h,Complex.real_smul]

theorem hermitianMatricesFromEntries_add {k N : ℕ} (z w : EntryIndex k N → ℂ) :
    hermitianMatricesFromEntries (z+w) = hermitianMatricesFromEntries z + hermitianMatricesFromEntries w := by
  rw [hermitianMatricesFromEntries,hermitianEntryProjection_add,matricesFromEntries_add]
  rfl

theorem hermitianMatricesFromEntries_real_smul {k N : ℕ} (t : ℝ) (z : EntryIndex k N → ℂ) :
    hermitianMatricesFromEntries (t • z) = t • hermitianMatricesFromEntries z := by
  rw [hermitianMatricesFromEntries,hermitianEntryProjection_real_smul,matricesFromEntries_real_smul]
  rfl

/-- The real-coordinate direction, including diagonal entries. -/
def hermitianRealDirection {k N : ℕ} (a : EntryIndex k N) :=
  hermitianMatricesFromEntries (Pi.single a 1)

/-- The imaginary direction is zero at diagonal entries. -/
def hermitianImaginaryDirection {k N : ℕ} (a : EntryIndex k N) :=
  hermitianMatricesFromEntries (Pi.single a Complex.I)

/-- The global Hermitian extension is affine in each complex entry, viewed
as two real coordinates. -/
theorem hermitianMatricesFromEntries_replaceEntry {k N : ℕ} (a : EntryIndex k N)
    (x : ℂ) (y : OtherEntry a → ℂ) :
    hermitianMatricesFromEntries (replaceEntry a x y) =
      hermitianMatricesFromEntries (replaceEntry a 0 y) +
        x.re • hermitianRealDirection a + x.im • hermitianImaginaryDirection a := by
  have hx : Pi.single a x = x.re • (Pi.single a (1 : ℂ) : EntryIndex k N → ℂ) +
      x.im • (Pi.single a Complex.I : EntryIndex k N → ℂ) := by
    funext j
    by_cases h : j = a
    · simp [Pi.single_apply,h,Complex.real_smul,Complex.re_add_im]
    · simp [Pi.single_apply,h]
  rw [replaceEntry_add_single,hermitianMatricesFromEntries_add,hx,hermitianMatricesFromEntries_add,
    hermitianMatricesFromEntries_real_smul,hermitianMatricesFromEntries_real_smul]
  simp only [hermitianRealDirection,hermitianImaginaryDirection,add_assoc]

/-- The global extension coincides pointwise with every original Wigner matrix. -/
theorem WignerInput.hermitianMatricesFromEntries_entryTuple
    {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : WignerInput k β Ω μ) (N : ℕ) (ω : Ω) :
    hermitianMatricesFromEntries (W.entryTuple N ω) = fun r => W.X N r ω := by
  have he : hermitianEntryProjection (W.entryTuple N ω) = W.entryTuple N ω := by
    funext a
    rcases a with ⟨r,⟨⟨i,j⟩,hij⟩⟩
    by_cases h : i = j
    · subst j
      simp only [hermitianEntryProjection,if_pos rfl,entryTuple]
      apply Complex.ext
      · rfl
      · simpa using (W.diagonal_im_eq_zero N r ω i).symm
    · simp [hermitianEntryProjection,h]
  rw [hermitianMatricesFromEntries,he,W.matricesFromEntries_entryTuple]

/-- Projecting diagonal coordinates leaves the real direction unchanged. -/
theorem hermitianRealDirection_eq {k N : ℕ} (a : EntryIndex k N) :
    hermitianRealDirection a = entryRealDirection a := by
  unfold hermitianRealDirection hermitianMatricesFromEntries entryRealDirection
  apply congrArg matricesFromEntries
  funext j
  by_cases hj : j = a
  · subst j
    simp [hermitianEntryProjection]
  · simp [hermitianEntryProjection,Pi.single_apply,hj]

/-- The imaginary direction is exactly the off-diagonal direction, and
vanishes for a diagonal independent entry. -/
theorem hermitianImaginaryDirection_eq {k N : ℕ} (a : EntryIndex k N) :
    hermitianImaginaryDirection a =
      if a.2.1.1 = a.2.1.2 then 0 else entryImaginaryDirection a := by
  have he : hermitianEntryProjection (Pi.single a Complex.I) =
      if a.2.1.1 = a.2.1.2 then 0 else Pi.single a Complex.I := by
    funext j
    by_cases hj : j = a
    · subst j
      by_cases h : a.2.1.1 = a.2.1.2 <;> simp [hermitianEntryProjection,h]
    · by_cases h : a.2.1.1 = a.2.1.2 <;>
        simp [hermitianEntryProjection,Pi.single_apply,hj,h]
  unfold hermitianImaginaryDirection hermitianMatricesFromEntries
  rw [he]
  split_ifs
  · funext r i j
    simp [matricesFromEntries]
  · rfl

/-- Reconstructing a single diagonal coordinate gives one matrix unit. -/
theorem matricesFromEntries_single_diagonal {k N : ℕ} (r : Fin k) (i : Fin N) (c : ℂ) :
    matricesFromEntries (Pi.single (r,⟨(i,i),le_rfl⟩) c) =
      fun s => if s = r then Matrix.stdBasisMatrix i i c else 0 := by
  funext s p q
  by_cases hs : s = r <;> by_cases hp : p = i <;> by_cases hq : q = i <;>
    simp_all [matricesFromEntries,Pi.single_apply,Prod.mk.injEq,Subtype.mk.injEq,
      Matrix.stdBasisMatrix,Matrix.of_apply]
  all_goals split_ifs <;> simp_all

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The concrete scalar coefficient observable of one physical entry. -/
def physicalWordFunctional {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (φ : Matrix n n (Matrix m m ℂ) →ₗ[ℂ] ℂ) (U : Matrix n n (Matrix m m ℂ)) :
    Matrix (m × n) (m × n) ℂ →L[ℝ] ℂ :=
  (((φ.comp (LinearMap.mulLeft ℂ U)).comp physicalBlocks.toLinearMap).restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem physicalWordFunctional_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (φ : Matrix n n (Matrix m m ℂ) →ₗ[ℂ] ℂ) (U : Matrix n n (Matrix m m ℂ))
    (T : Matrix (m × n) (m × n) ℂ) :
    physicalWordFunctional φ U T = φ (U * physicalBlocks T) := rfl

namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

/-- Every real direction agrees with the direction in the actual covariance sum. -/
theorem physicalBlocks_hermitianRealDirection (a : EntryIndex k N) :
    physicalBlocks (P.entryLinearPart (hermitianRealDirection a)) =
      physicalEntryDirection P.K a false := by
  rw [hermitianRealDirection_eq]
  rcases a with ⟨r,⟨⟨i,j⟩,hij⟩⟩
  by_cases he : i = j
  · subst j
    rw [P.physicalBlocks_entryLinearPart,entryRealDirection,
      matricesFromEntries_single_diagonal,P.physicalRandomPart_single]
    ext p q a b
    simp [physicalEntryDirection,Matrix.stdBasisMatrix,Matrix.of_apply]
    split_ifs <;> (try simp only [Matrix.zero_apply]) <;> ring
  · simpa [physicalEntryDirection,he] using
      P.physicalBlocks_entryRealDirection r i j (lt_of_le_of_ne hij he)

/-- The same equality holds for imaginary directions, including their
vanishing on the diagonal. -/
theorem physicalBlocks_hermitianImaginaryDirection (a : EntryIndex k N) :
    physicalBlocks (P.entryLinearPart (hermitianImaginaryDirection a)) =
      physicalEntryDirection P.K a true := by
  rw [hermitianImaginaryDirection_eq]
  rcases a with ⟨r,⟨⟨i,j⟩,hij⟩⟩
  by_cases he : i = j
  · subst j
    have hzero : P.entryLinearPart (0 : Fin k → Matrix (Fin N) (Fin N) ℂ) = 0 := by
      ext ai bj
      simp [Pencil.entryLinearPart]
    simp [physicalEntryDirection,hzero]
  · simp only [he,if_false]
    simpa [physicalEntryDirection,he] using
      P.physicalBlocks_entryImaginaryDirection r i j (lt_of_le_of_ne hij he)

/-- Exact affine evaluated pencil for the everywhere Hermitian extension. -/
theorem evaluate_hermitianReplaceEntry (z : ℂ) (a : EntryIndex k N)
    (x : ℂ) (y : OtherEntry a → ℂ) :
    P.evaluate z (hermitianMatricesFromEntries (replaceEntry a x y)) =
      P.evaluate z (hermitianMatricesFromEntries (replaceEntry a 0 y)) -
        x.re • P.entryLinearPart (hermitianRealDirection a) -
        x.im • P.entryLinearPart (hermitianImaginaryDirection a) := by
  rw [hermitianMatricesFromEntries_replaceEntry]
  ext ai bj
  simp only [Pencil.evaluate,Pencil.entryLinearPart,Pi.add_apply,Pi.smul_apply,
    Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,mul_add,mul_smul_comm,
    Finset.sum_add_distrib,Finset.smul_sum]
  abel

/-- All frozen-entry matrices are invertible off the real spectral axis. -/
theorem evaluate_hermitianReplaceEntry_isUnit (p : NCPolynomial k) (hP : P.Realizes p)
    (z : ℂ) (hz : z.im ≠ 0) (a : EntryIndex k N) (x : ℂ) (y : OtherEntry a → ℂ) :
    IsUnit (P.evaluate z (hermitianMatricesFromEntries (replaceEntry a x y))) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  exact (hP N _ z (hermitianMatricesFromEntries_hermitian _) hz).1

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A two-resolvent expression on the globally Hermitian extension. -/
def hermitianTwoResolventExpression (zs zt : ℂ) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) :
    ResolventExpression (Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) :=
  .mul (.mul (.inverse (P.evaluate zs (hermitianMatricesFromEntries (replaceEntry a 0 y))))
    (.observable B)) (.inverse (P.evaluate zt (hermitianMatricesFromEntries (replaceEntry a 0 y))))

/-- Every frozen configuration and both diagonal/off-diagonal entry kinds
have globally valid inverse expressions. -/
theorem hermitianTwoResolventExpression_valid
    (p : NCPolynomial k) (hP : P.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) (x t : ℝ) :
    ResolventExpression.valid₂
      (P.entryLinearPart (hermitianRealDirection a))
      (P.entryLinearPart (hermitianImaginaryDirection a)) x t
      (P.hermitianTwoResolventExpression zs zt a y B) := by
  have h (z : ℂ) (hz : z.im ≠ 0) :
      IsUnit (P.evaluate z (hermitianMatricesFromEntries (replaceEntry a 0 y)) -
        x • P.entryLinearPart (hermitianRealDirection a) -
        t • P.entryLinearPart (hermitianImaginaryDirection a)) := by
    have hu := P.evaluate_hermitianReplaceEntry_isUnit p hP z hz a (⟨x,t⟩ : ℂ) y
    rw [P.evaluate_hermitianReplaceEntry z a (⟨x,t⟩ : ℂ) y] at hu
    exact hu
  exact ⟨⟨h zs hs,trivial⟩,h zt ht⟩

/-- A globally defined genuine bivariate jet of the actual resolvent word. -/
def hermitianTwoResolventJet
    (p : NCPolynomial k) (hP : P.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ) :
    BivariateSmoothJet :=
  (P.hermitianTwoResolventExpression zs zt a y B).smoothJet
    (P.entryLinearPart (hermitianRealDirection a)) (P.entryLinearPart (hermitianImaginaryDirection a))
    (P.hermitianTwoResolventExpression_valid p hP zs zt hs ht a y B) φ

/-- The zeroth jet is the actual generalized-resolvent word at every
replacement value. -/
theorem hermitianTwoResolventJet_value
    (p : NCPolynomial k) (hP : P.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ) (x : ℂ) :
    (P.hermitianTwoResolventJet p hP zs zt hs ht a y B φ).value (0,0) x.re x.im =
      φ ((P.evaluate zs (hermitianMatricesFromEntries (replaceEntry a x y)))⁻¹ * B *
        (P.evaluate zt (hermitianMatricesFromEntries (replaceEntry a x y)))⁻¹) := by
  rw [P.evaluate_hermitianReplaceEntry zs a x y,P.evaluate_hermitianReplaceEntry zt a x y]
  simp only [hermitianTwoResolventJet,ResolventExpression.smoothJet,
    ResolventExpression.mixedDerivative,Function.iterate_zero,Function.id_def,
    hermitianTwoResolventExpression,ResolventExpression.eval₂,
    Matrix.nonsing_inv_eq_ringInverse]

/-- The first mixed derivative is precisely the two terms which contract
with the actual second cumulant. -/
theorem hermitianTwoResolventJet_first
    (p : NCPolynomial k) (hP : P.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ) (x : ℂ) (b : Bool) :
    let Gs := (P.evaluate zs (hermitianMatricesFromEntries (replaceEntry a x y)))⁻¹
    let Gt := (P.evaluate zt (hermitianMatricesFromEntries (replaceEntry a x y)))⁻¹
    let V := P.entryLinearPart (if b then hermitianImaginaryDirection a else hermitianRealDirection a)
    (P.hermitianTwoResolventJet p hP zs zt hs ht a y B φ).value
      (if b then (0,1) else (1,0)) x.re x.im =
        φ (Gs * V * (Gs * B * Gt) + (Gs * B * Gt) * V * Gt) := by
  dsimp only
  rw [P.evaluate_hermitianReplaceEntry zs a x y,P.evaluate_hermitianReplaceEntry zt a x y]
  cases b <;>
    simp only [Bool.false_eq_true,if_false,if_true,hermitianTwoResolventJet,
      ResolventExpression.smoothJet,ResolventExpression.mixedDerivative,
      Function.iterate_zero,Function.iterate_one,Function.id_def,
      hermitianTwoResolventExpression,ResolventExpression.differentiate,
      ResolventExpression.eval₂,zero_mul,mul_zero,add_zero,zero_add,
      Matrix.nonsing_inv_eq_ringInverse,mul_assoc]

/-- In physical blocks the first derivative is exactly the cut word used
in the actual covariance contraction, for every entry and both coordinates. -/
theorem hermitianProjectedJet_first
    (p : NCPolynomial k) (hP : P.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ) (Ba : InternalMatrix d)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ) (x : ℂ) (b : Bool) :
    let U := physicalEntryDirection P.K a b
    let X := hermitianMatricesFromEntries (replaceEntry a x y)
    let Gs := P.physicalResolvent zs X
    let Gt := P.physicalResolvent zt X
    let Y := P.physicalTwoResolvent zs zt X Ba
    (P.hermitianTwoResolventJet p hP zs zt hs ht a y
      (physicalBlocks.symm (physicalLift Ba)) (physicalWordFunctional φ U)).value
        (if b then (0,1) else (1,0)) x.re x.im =
      φ (U * (Gs * U * Y + Y * U * Gt)) := by
  dsimp only
  rw [P.hermitianTwoResolventJet_first,physicalWordFunctional_apply]
  have hv : physicalBlocks (P.entryLinearPart
      (if b then hermitianImaginaryDirection a else hermitianRealDirection a)) =
        physicalEntryDirection P.K a b := by
    cases b
    · exact P.physicalBlocks_hermitianRealDirection a
    · exact P.physicalBlocks_hermitianImaginaryDirection a
  simp only [map_add,map_mul,hv,AlgEquiv.apply_symm_apply,
    physicalResolvent,physicalTwoResolvent]

/-- The coefficient jet's zeroth value is the original physical observable. -/
theorem hermitianProjectedJet_value
    (p : NCPolynomial k) (hP : P.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ) (Ba : InternalMatrix d)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ) (x : ℂ) (b : Bool) :
    (P.hermitianTwoResolventJet p hP zs zt hs ht a y
      (physicalBlocks.symm (physicalLift Ba))
      (physicalWordFunctional φ (physicalEntryDirection P.K a b))).value (0,0) x.re x.im =
      φ (physicalEntryDirection P.K a b *
        P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries (replaceEntry a x y)) Ba) := by
  rw [P.hermitianTwoResolventJet_value,physicalWordFunctional_apply]
  simp only [map_mul,AlgEquiv.apply_symm_apply,physicalTwoResolvent,physicalResolvent]

/-- Every mixed derivative contains at most one marked regular observable. -/
theorem hermitianTwoResolvent_regularDegree (zs zt : ℂ) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) (q : ℕ × ℕ) :
    ResolventExpression.regularDegree
      (ResolventExpression.mixedDerivative (P.hermitianTwoResolventExpression zs zt a y B)
        (P.entryLinearPart (hermitianRealDirection a))
        (P.entryLinearPart (hermitianImaginaryDirection a)) q) ≤ 1 := by
  exact (ResolventExpression.regularDegree_iterate_differentiate_le _ _ _).trans
    (ResolventExpression.regularDegree_iterate_differentiate_le _ _ _)

end Pencil
end PolynomialWigner
