import PolynomialWigner.HermitianEntryJets
import PolynomialWigner.CumulantDysonAssembly

/-!
# Actual jets of the high-moment observable

These definitions construct the smooth jets used in the independent-entry
cumulant identity from actual two-resolvent traces and their conjugates.
The original value, frozen-entry consistency, and product-rule covariance
cut are proved, rather than assumed as a separate derivative family.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The deterministic data of one two-resolvent trace observable. -/
structure TwoResolventTraceData (d : ℕ) where
  zs : ℂ
  zt : ℂ
  hs : zs.im ≠ 0
  ht : zt.im ≠ 0
  Ba : InternalMatrix d
  Bb : InternalMatrix d

namespace TwoResolventTraceData
variable {k d N : ℕ} (T : TwoResolventTraceData d) (P : Pencil k d)

/-- The original normalized trace of the actual generalized resolvents. -/
def matrixValue (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  Matrix.trace (T.Bb * physicalBlockMean (N : ℂ)⁻¹
    (P.physicalTwoResolvent T.zs T.zt X T.Ba))

/-- Its everywhere defined jet under one independent-entry replacement. -/
def jet (p : NCPolynomial k) (hP : P.Realizes p) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ) : BivariateSmoothJet :=
  P.hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht a y
    (physicalBlocks.symm (physicalLift T.Ba)) (projectedPhysicalTrace (N : ℂ)⁻¹ T.Bb)

/-- The certified trace jet equals the actual observable at every replacement. -/
theorem jet_value (p : NCPolynomial k) (hP : P.Realizes p) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ) (x : ℂ) :
    (T.jet P p hP a y).value (0,0) x.re x.im =
      T.matrixValue P (hermitianMatricesFromEntries (replaceEntry a x y)) := by
  rw [jet,P.hermitianTwoResolventJet_value,projectedPhysicalTrace_apply]
  simp only [map_mul,AlgEquiv.apply_symm_apply,matrixValue,
    Pencil.physicalTwoResolvent,Pencil.physicalResolvent]

end TwoResolventTraceData

/-- The article's scalar high-moment test on the original matrix tuple. -/
def actualHighMomentTest {k d N : ℕ} (P : Pencil k d) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (q : ℕ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  star (T.matrixValue P X) *
    (1 + ((l.map (fun S => ‖S.matrixValue P X‖^2)).sum : ℝ) : ℂ)^q

/-- Polynomial/conjugate differentiation produces a genuine jet of the
high-moment test for every frozen entry configuration. -/
def actualHighMomentJet {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (a : EntryIndex k N) (y : OtherEntry a → ℂ) : BivariateSmoothJet :=
  (SmoothTestExpression.highMomentTest (T.jet P p hP a y)
    (l.map (fun S => S.jet P p hP a y)) q).smoothJet

theorem actualHighMomentJet_value {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (a : EntryIndex k N) (y : OtherEntry a → ℂ) (x : ℂ) :
    (actualHighMomentJet P p hP T l q a y).value (0,0) x.re x.im =
      actualHighMomentTest P T l q (hermitianMatricesFromEntries (replaceEntry a x y)) := by
  rw [actualHighMomentJet,SmoothTestExpression.highMomentTest_value,T.jet_value]
  simp only [List.map_map,Function.comp_def,TwoResolventTraceData.jet_value,actualHighMomentTest]

/-- The scalar coefficient observable and scalar high-moment test are
multiplied before differentiating, exactly as in the entry expansion. -/
def actualEntryMomentJet {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (y : OtherEntry v.1 → ℂ) : BivariateSmoothJet :=
  (SmoothTestExpression.mul
    (.atom (P.hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht v.1 y
      (physicalBlocks.symm (physicalLift T.Ba))
      (physicalWordFunctional φ (physicalEntryDirection P.K v.1 v.2))) (0,0))
    (.atom (actualHighMomentJet P p hP T l q v.1 y) (0,0))).smoothJet

/-- Canonical evaluation of a frozen jet on the full entry tuple. -/
def entryJetObservable {k N : ℕ} (a : EntryIndex k N)
    (J : (OtherEntry a → ℂ) → BivariateSmoothJet) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) : ℂ :=
  (J (fun j => z j)).value q (z a).re (z a).im

/-- Freezing and replacing the selected coordinate are exact inverse
operations on all remaining coordinates. -/
theorem entryJetObservable_replaceEntry {k N : ℕ} (a : EntryIndex k N)
    (J : (OtherEntry a → ℂ) → BivariateSmoothJet) (q : ℕ × ℕ)
    (y : OtherEntry a → ℂ) (x : ℂ) :
    entryJetObservable a J q (replaceEntry a x y) = (J y).value q x.re x.im := by
  have hr : (fun j : OtherEntry a => replaceEntry a x y j) = y := by
    funext j
    exact replaceEntry_other a x y j
  simp only [entryJetObservable,hr,replaceEntry_same]

/-- The actual mixed derivative family to insert in the averaged cumulant
formula. It is built from inverse differentiation and the product rule. -/
def actualEntryMomentDerivative {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (m : ℕ × ℕ) (z : EntryIndex k N → ℂ) : ℂ :=
  entryJetObservable v.1 (actualEntryMomentJet P p hP T l q φ v) m z

/-- Its frozen-entry consistency is a theorem, with no chosen derivative
or smoothness assumption. -/
theorem actualEntryMomentDerivative_frozen {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (m : ℕ × ℕ) (y : OtherEntry v.1 → ℂ) (x : ℂ) :
    (actualEntryMomentJet P p hP T l q φ v y).value m x.re x.im =
      actualEntryMomentDerivative P p hP T l q φ v m (replaceEntry v.1 x y) := by
  exact (entryJetObservable_replaceEntry v.1 _ m y x).symm

/-- The matching first derivative of the scalar high-moment test. -/
def actualHighMomentDerivative {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) : ℂ :=
  entryJetObservable v.1 (actualHighMomentJet P p hP T l q v.1)
    (if v.2 then (0,1) else (1,0)) z

/-- The canonical zeroth derivative is the actual coefficient observable
multiplied by the high-moment test. -/
theorem actualEntryMomentDerivative_zero {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) :
    actualEntryMomentDerivative P p hP T l q φ v (0,0) z =
      φ (physicalEntryDirection P.K v.1 v.2 *
        P.physicalTwoResolvent T.zs T.zt (hermitianMatricesFromEntries z) T.Ba) *
      actualHighMomentTest P T l q (hermitianMatricesFromEntries z) := by
  have hz : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  change _ * _ = _
  simp only [SmoothTestExpression.eval]
  rw [P.hermitianProjectedJet_value,actualHighMomentJet_value,hz]

/-- The first derivative is exactly the covariance cut plus the derivative
of the high-moment test, with every factor an actual matrix observable. -/
theorem actualEntryMomentDerivative_first {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) :
    let U := physicalEntryDirection P.K v.1 v.2
    let X := hermitianMatricesFromEntries z
    let Gs := P.physicalResolvent T.zs X
    let Gt := P.physicalResolvent T.zt X
    let Y := P.physicalTwoResolvent T.zs T.zt X T.Ba
    actualEntryMomentDerivative P p hP T l q φ v
      (if v.2 then (0,1) else (1,0)) z =
      φ (U * (Gs * U * Y + Y * U * Gt)) * actualHighMomentTest P T l q X +
        φ (U * Y) * actualHighMomentDerivative P p hP T l q v z := by
  have hz : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  dsimp only
  unfold actualEntryMomentDerivative entryJetObservable actualEntryMomentJet
  rw [smoothJet_product_first,P.hermitianProjectedJet_first,
    P.hermitianProjectedJet_value,actualHighMomentJet_value,hz]
  rfl

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- Zeroth derivatives on the original probability space need no auxiliary
identification assumption. -/
theorem actualEntryMomentDerivative_zero {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (ω : Ω) :
    PolynomialWigner.actualEntryMomentDerivative P p hP T l q φ v (0,0) (W.entryTuple N ω) =
      φ (physicalEntryDirection P.K v.1 v.2 *
        P.physicalTwoResolvent T.zs T.zt (fun r => W.X N r ω) T.Ba) *
      actualHighMomentTest P T l q (fun r => W.X N r ω) := by
  rw [PolynomialWigner.actualEntryMomentDerivative_zero,W.hermitianMatricesFromEntries_entryTuple]

/-- The product-rule cut on the original ensemble follows from genuine
inverse differentiation, for all physical entries including diagonals. -/
theorem actualEntryMomentDerivative_first {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (q : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (ω : Ω) :
    let U := physicalEntryDirection P.K v.1 v.2
    let X := fun r => W.X N r ω
    let Gs := P.physicalResolvent T.zs X
    let Gt := P.physicalResolvent T.zt X
    let Y := P.physicalTwoResolvent T.zs T.zt X T.Ba
    PolynomialWigner.actualEntryMomentDerivative P p hP T l q φ v
      (if v.2 then (0,1) else (1,0)) (W.entryTuple N ω) =
      φ (U * (Gs * U * Y + Y * U * Gt)) * actualHighMomentTest P T l q X +
        φ (U * Y) * actualHighMomentDerivative P p hP T l q v (W.entryTuple N ω) := by
  dsimp only
  rw [PolynomialWigner.actualEntryMomentDerivative_first,W.hermitianMatricesFromEntries_entryTuple]

end WignerInput
end PolynomialWigner
