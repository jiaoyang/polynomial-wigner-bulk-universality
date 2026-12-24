import PolynomialWigner.ContinuousMomentJets

/-!
# Polynomial growth and integrability of actual derivative jets

All derivative orders are finite sums and products of generalized resolvents.
A rough polynomial bound for those inverses therefore propagates to every
mixed derivative, including the conjugated high-moment test. This separates
the deterministic Schur growth estimate from the subsequent measure theory.
-/
noncomputable section
open MeasureTheory
namespace PolynomialWigner

/-- A norm bound by a finite power of a positive size function. Constants
and exponents may depend on the fixed derivative order and matrix size. -/
def NormPolynomialBound {Z A : Type*} [Norm A] (R : Z → ℝ) (f : Z → A) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ z, ‖f z‖ ≤ C * R z ^ m

namespace NormPolynomialBound
variable {Z : Type*} {R : Z → ℝ}

theorem constant {A : Type*} [NormedAddCommGroup A] (c : A) :
    NormPolynomialBound R (fun _ => c) :=
  ⟨‖c‖,norm_nonneg _,0,fun _ => by simp⟩

theorem add {A : Type*} [NormedAddCommGroup A] {f g : Z → A}
    (hf : NormPolynomialBound R f) (hg : NormPolynomialBound R g) (hR : ∀ z, 1 ≤ R z) :
    NormPolynomialBound R (fun z => f z + g z) := by
  obtain ⟨C,hC,m,hf⟩ := hf
  obtain ⟨D,hD,n,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,m+n,fun z => ?_⟩
  have hm := pow_le_pow_right₀ (hR z) (Nat.le_add_right m n)
  have hn := pow_le_pow_right₀ (hR z) (Nat.le_add_left n m)
  calc
    ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C*R z^m+D*R z^n := add_le_add (hf z) (hg z)
    _ ≤ C*R z^(m+n)+D*R z^(m+n) := add_le_add
      (mul_le_mul_of_nonneg_left hm hC) (mul_le_mul_of_nonneg_left hn hD)
    _ = _ := by ring

theorem mul {A : Type*} [NormedRing A] {f g : Z → A}
    (hf : NormPolynomialBound R f) (hg : NormPolynomialBound R g) (hR : ∀ z, 1 ≤ R z) :
    NormPolynomialBound R (fun z => f z * g z) := by
  obtain ⟨C,hC,m,hf⟩ := hf
  obtain ⟨D,hD,n,hg⟩ := hg
  refine ⟨C*D,mul_nonneg hC hD,m+n,fun z => ?_⟩
  calc
    ‖f z * g z‖ ≤ ‖f z‖ * ‖g z‖ := norm_mul_le _ _
    _ ≤ (C*R z^m)*(D*R z^n) := mul_le_mul (hf z) (hg z) (norm_nonneg _)
      (mul_nonneg hC (pow_nonneg (zero_le_one.trans (hR z)) _))
    _ = _ := by rw [pow_add]; ring

theorem conjugate {f : Z → ℂ} (hf : NormPolynomialBound R f) :
    NormPolynomialBound R (fun z => star (f z)) := by
  obtain ⟨C,hC,m,hf⟩ := hf
  exact ⟨C,hC,m,fun z => by simpa using hf z⟩

theorem continuousLinearMap {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : Z → A}
    (hf : NormPolynomialBound R f) (φ : A →L[ℝ] B) :
    NormPolynomialBound R (fun z => φ (f z)) := by
  obtain ⟨C,hC,m,hf⟩ := hf
  refine ⟨‖φ‖*C,mul_nonneg (norm_nonneg _) hC,m,fun z => ?_⟩
  exact (φ.le_opNorm (f z)).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hf z) (norm_nonneg φ))

/-- A measurable polynomially bounded observable is integrable whenever
the size function has all finite moments. -/
theorem integrable {A : Type*} [NormedAddCommGroup A] [MeasurableSpace Z]
    {μ : Measure Z} {f : Z → A} (hf : NormPolynomialBound R f)
    (hm : AEStronglyMeasurable f μ) (hRi : ∀ m : ℕ, Integrable (fun z => R z^m) μ) :
    Integrable f μ := by
  obtain ⟨C,hC,m,hf⟩ := hf
  exact ((hRi m).const_mul C).mono' hm (Filter.Eventually.of_forall hf)
end NormPolynomialBound

namespace SupportedResolventWord
/-- The supported-word representation propagates rough inverse bounds at
all orders without requiring a separate derivative growth assumption. -/
theorem polynomialBound_eval {Z A : Type*} [NormedRing A] (R : Z → ℝ)
    (hR : ∀ z, 1 ≤ R z) (e : SupportedResolventWord)
    (G : Bool → Z → A) (Y : Z → A) (U : Bool → A)
    (hG : ∀ b, NormPolynomialBound R (G b)) (hY : NormPolynomialBound R Y) :
    NormPolynomialBound R (fun z => eval (fun b => G b z) (Y z) U e) := by
  induction e with
  | zero => exact .constant 0
  | single b => exact hG b
  | regular => exact hY
  | add e f he hf => exact he.add hf hR
  | join b e f he hf => exact (he.mul (.constant (U b)) hR).mul hf hR
end SupportedResolventWord

/-- Families of test expressions whose atom derivatives have polynomial growth. -/
inductive PolynomialTestFamily {Z : Type*} (R : Z → ℝ) (x y : Z → ℝ) :
    (Z → SmoothTestExpression) → Prop
  | constant (c : Z → ℂ) (hc : NormPolynomialBound R c) :
      PolynomialTestFamily R x y (fun z => .constant (c z))
  | atom (F : Z → BivariateSmoothJet) (p : ℕ × ℕ)
      (hF : ∀ q, NormPolynomialBound R (fun z => (F z).value q (x z) (y z))) :
      PolynomialTestFamily R x y (fun z => .atom (F z) p)
  | add {e f : Z → SmoothTestExpression} (he : PolynomialTestFamily R x y e)
      (hf : PolynomialTestFamily R x y f) : PolynomialTestFamily R x y (fun z => .add (e z) (f z))
  | mul {e f : Z → SmoothTestExpression} (he : PolynomialTestFamily R x y e)
      (hf : PolynomialTestFamily R x y f) : PolynomialTestFamily R x y (fun z => .mul (e z) (f z))
  | conjugate {e : Z → SmoothTestExpression} (he : PolynomialTestFamily R x y e) :
      PolynomialTestFamily R x y (fun z => .conjugate (e z))

namespace PolynomialTestFamily
variable {Z : Type*} {R x y : Z → ℝ}

theorem eval_bound {e : Z → SmoothTestExpression} (he : PolynomialTestFamily R x y e)
    (hR : ∀ z, 1 ≤ R z) :
    NormPolynomialBound R (fun z => SmoothTestExpression.eval (x z) (y z) (e z)) := by
  induction he with
  | constant c hc => exact hc
  | atom F p hF => exact hF p
  | add he hf ih ih' => exact ih.add ih' hR
  | mul he hf ih ih' => exact ih.mul ih' hR
  | conjugate he ih => exact ih.conjugate

theorem differentiate {e : Z → SmoothTestExpression} (he : PolynomialTestFamily R x y e) (b : Bool) :
    PolynomialTestFamily R x y (fun z => SmoothTestExpression.differentiate b (e z)) := by
  induction he with
  | constant c hc => exact .constant (fun _ => 0) (.constant 0)
  | atom F p hF => exact .atom F _ hF
  | add he hf ih ih' => exact .add ih ih'
  | mul he hf ih ih' => exact .add (.mul ih hf) (.mul he ih')
  | conjugate he ih => exact .conjugate ih

theorem iterate_differentiate {e : Z → SmoothTestExpression}
    (he : PolynomialTestFamily R x y e) (b : Bool) (m : ℕ) :
    PolynomialTestFamily R x y (fun z => (SmoothTestExpression.differentiate b)^[m] (e z)) := by
  induction m with
  | zero => exact he
  | succ m ih => simpa only [Function.iterate_succ_apply'] using ih.differentiate b

theorem smoothJet_value_bound {e : Z → SmoothTestExpression}
    (he : PolynomialTestFamily R x y e) (hR : ∀ z, 1 ≤ R z) (q : ℕ × ℕ) :
    NormPolynomialBound R (fun z => (e z).smoothJet.value q (x z) (y z)) :=
  ((he.iterate_differentiate true q.2).iterate_differentiate false q.1).eval_bound hR

theorem power {e : Z → SmoothTestExpression} (he : PolynomialTestFamily R x y e) (m : ℕ) :
    PolynomialTestFamily R x y (fun z => (e z).power m) := by
  induction m with
  | zero => exact .constant (fun _ => 1) (.constant 1)
  | succ m ih => exact .mul ih he

theorem sum {ι : Type*} (l : List ι) (e : ι → Z → SmoothTestExpression)
    (he : ∀ i ∈ l, PolynomialTestFamily R x y (e i)) :
    PolynomialTestFamily R x y (fun z => SmoothTestExpression.sum (l.map (fun i => e i z))) := by
  induction l with
  | nil => exact .constant (fun _ => 0) (.constant 0)
  | cons i l ih => exact .add (he i (by simp)) (ih (fun j hj => he j (by simp [hj])))

theorem highMomentTest (F : Z → BivariateSmoothJet) (l : List (Z → BivariateSmoothJet)) (m : ℕ)
    (hF : ∀ q, NormPolynomialBound R (fun z => (F z).value q (x z) (y z)))
    (hl : ∀ G ∈ l, ∀ q, NormPolynomialBound R (fun z => (G z).value q (x z) (y z))) :
    PolynomialTestFamily R x y (fun z => SmoothTestExpression.highMomentTest
      (F z) (l.map (fun G => G z)) m) := by
  apply PolynomialTestFamily.mul
  · exact .conjugate (.atom F (0,0) hF)
  · apply PolynomialTestFamily.power
    apply PolynomialTestFamily.add (.constant (fun _ => 1) (.constant 1))
    have hh := PolynomialTestFamily.sum l
      (fun G z => SmoothTestExpression.mul (.atom (G z) (0,0)) (.conjugate (.atom (G z) (0,0))))
      (fun G hG => PolynomialTestFamily.mul (.atom G (0,0) (hl G hG))
        (.conjugate (.atom G (0,0) (hl G hG))))
    simpa only [List.map_map,Function.comp_def] using hh
end PolynomialTestFamily

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Every actual resolvent derivative has polynomial growth once the two
undifferentiated generalized resolvents do. -/
theorem Pencil.polynomialBound_hermitianTwoResolventJet {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z, 1 ≤ R z)
    (hGs : NormPolynomialBound R (fun z => (P.evaluate zs (hermitianMatricesFromEntries z))⁻¹))
    (hGt : NormPolynomialBound R (fun z => (P.evaluate zt (hermitianMatricesFromEntries z))⁻¹))
    (a : EntryIndex k N)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ) (q : ℕ × ℕ) :
    NormPolynomialBound R (fun z : EntryIndex k N → ℂ =>
      (P.hermitianTwoResolventJet p hP zs zt hs ht a (fun j => z j) B φ).value q
        (z a).re (z a).im) := by
  have he (z : EntryIndex k N → ℂ) :
      replaceEntry a (z a) (fun j : OtherEntry a => z j) = z :=
    replaceEntry_original (fun j z => z j) a z
  simp_rw [P.hermitianTwoResolventJet_supported,he]
  apply NormPolynomialBound.continuousLinearMap
  apply SupportedResolventWord.polynomialBound_eval R hR
  · intro b
    cases b
    · exact hGs
    · exact hGt
  · exact (hGs.mul (.constant B) hR).mul hGt hR

/-- Polynomial growth of the high-moment test jet is inherited from a finite
list of original generalized resolvents. -/
theorem polynomialBound_actualHighMomentJet {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z, 1 ≤ R z)
    (hG : ∀ S ∈ T :: l, ∀ b : Bool, NormPolynomialBound R
      (fun z => (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹))
    (m : ℕ) (a : EntryIndex k N) (q : ℕ × ℕ) :
    NormPolynomialBound R (fun z : EntryIndex k N → ℂ =>
      (actualHighMomentJet P p hP T l m a (fun j => z j)).value q (z a).re (z a).im) := by
  have h (S : TwoResolventTraceData d) (hS : S ∈ T :: l) (q : ℕ × ℕ) :
      NormPolynomialBound R (fun z : EntryIndex k N → ℂ =>
        (S.jet P p hP a (fun j => z j)).value q (z a).re (z a).im) :=
    P.polynomialBound_hermitianTwoResolventJet p hP S.zs S.zt S.hs S.ht R hR
      (hG S hS false) (hG S hS true) a _ _ q
  have hf := PolynomialTestFamily.highMomentTest
    (fun z : EntryIndex k N → ℂ => T.jet P p hP a (fun j => z j))
    (l.map (fun S z => S.jet P p hP a (fun j => z j))) m (h T (by simp))
    (by intro G hG; obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hG; exact h S (by simp [hS]))
  simpa only [actualHighMomentJet,List.map_map,Function.comp_def] using
    hf.smoothJet_value_bound hR q

/-- All derivatives appearing in the actual independent-entry cumulant
formula have polynomial growth, proved from undifferentiated inverse bounds. -/
theorem polynomialBound_actualEntryMomentDerivative {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z, 1 ≤ R z)
    (hG : ∀ S ∈ T :: l, ∀ b : Bool, NormPolynomialBound R
      (fun z => (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹))
    (m : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (q : ℕ × ℕ) :
    NormPolynomialBound R (actualEntryMomentDerivative P p hP T l m φ v q) := by
  apply PolynomialTestFamily.smoothJet_value_bound _ hR
  apply PolynomialTestFamily.mul
  · apply PolynomialTestFamily.atom
    intro q
    exact P.polynomialBound_hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht R hR
      (hG T (by simp) false) (hG T (by simp) true) v.1 _ _ q
  · apply PolynomialTestFamily.atom
    intro q
    exact polynomialBound_actualHighMomentJet P p hP T l R hR hG m v.1 q

/-- Integrability of every actual mixed derivative follows from rough inverse
growth and finite entry-size moments; it is not an independent jet hypothesis. -/
theorem integrable_actualEntryMomentDerivative {k d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (Z : Ω → (EntryIndex k N → ℂ)) (hZ : Measurable Z)
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z, 1 ≤ R z)
    (hRi : ∀ m : ℕ, Integrable (fun ω => R (Z ω)^m) μ)
    (hG : ∀ S ∈ T :: l, ∀ b : Bool, NormPolynomialBound R
      (fun z => (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹))
    (m : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (q : ℕ × ℕ) :
    Integrable (fun ω => actualEntryMomentDerivative P p hP T l m φ v q (Z ω)) μ := by
  obtain ⟨C,hC,r,hb⟩ := polynomialBound_actualEntryMomentDerivative P p hP T l R hR hG m φ v q
  apply NormPolynomialBound.integrable (R := fun ω => R (Z ω))
    (⟨C,hC,r,fun ω => hb (Z ω)⟩)
  · exact ((measurable_actualEntryMomentDerivative P p hP T l m φ v q).comp hZ).aestronglyMeasurable
  · exact hRi

/-- Entry-weighted target observables are integrable from the same moment
hypothesis, because a coordinate contributes only one additional power. -/
theorem integrable_coordinate_actualEntryMomentDerivative
    {k d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (Z : Ω → (EntryIndex k N → ℂ)) (hZ : Measurable Z)
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z, 1 ≤ R z)
    (hentry : ∀ z a, ‖z a‖ ≤ R z)
    (hRi : ∀ m : ℕ, Integrable (fun ω => R (Z ω)^m) μ)
    (hG : ∀ S ∈ T :: l, ∀ b : Bool, NormPolynomialBound R
      (fun z => (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹))
    (m : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (q : ℕ × ℕ) :
    Integrable (fun ω => (entryCoordinate v.2 (Z ω v.1) : ℂ) *
      actualEntryMomentDerivative P p hP T l m φ v q (Z ω)) μ := by
  have hc : NormPolynomialBound R (fun z => (entryCoordinate v.2 (z v.1) : ℂ)) := by
    refine ⟨1,zero_le_one,1,fun z => ?_⟩
    simpa only [one_mul,pow_one] using (norm_entryCoordinate_le v.2 (z v.1)).trans (hentry z v.1)
  obtain ⟨C,hC,r,hb⟩ := hc.mul
    (polynomialBound_actualEntryMomentDerivative P p hP T l R hR hG m φ v q) hR
  apply NormPolynomialBound.integrable (R := fun ω => R (Z ω)) (⟨C,hC,r,fun ω => hb (Z ω)⟩)
  · apply Measurable.aestronglyMeasurable
    exact (((Complex.measurable_ofReal.comp (measurable_entryCoordinate v.2)).comp
      ((measurable_pi_apply v.1).comp hZ)).mul
      ((measurable_actualEntryMomentDerivative P p hP T l m φ v q).comp hZ))
  · exact hRi

/-- The two individual product-rule terms are integrable, not just their
sum. This justifies the exact second-cumulant cancellation after integration. -/
theorem integrable_actualCoefficientTestProduct
    {k d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (Z : Ω → (EntryIndex k N → ℂ)) (hZ : Measurable Z)
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z, 1 ≤ R z)
    (hRi : ∀ m : ℕ, Integrable (fun ω => R (Z ω)^m) μ)
    (hG : ∀ S ∈ T :: l, ∀ b : Bool, NormPolynomialBound R
      (fun z => (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹))
    (m : ℕ) (a : EntryIndex k N)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ)
    (qA qF : ℕ × ℕ) :
    Integrable (fun ω =>
      (P.hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht a (fun j => Z ω j) B φ).value qA
        (Z ω a).re (Z ω a).im *
      (actualHighMomentJet P p hP T l m a (fun j => Z ω j)).value qF (Z ω a).re (Z ω a).im) μ := by
  have hbA := P.polynomialBound_hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht R hR
    (hG T (by simp) false) (hG T (by simp) true) a B φ qA
  have hbF := polynomialBound_actualHighMomentJet P p hP T l R hR hG m a qF
  obtain ⟨C,hC,r,hb⟩ := hbA.mul hbF hR
  apply NormPolynomialBound.integrable (R := fun ω => R (Z ω)) (⟨C,hC,r,fun ω => hb (Z ω)⟩)
  · exact ((((P.continuous_hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht a B φ qA).mul
      (continuous_actualHighMomentJet P p hP T l m a qF)).measurable).comp hZ).aestronglyMeasurable
  · exact hRi

end PolynomialWigner
