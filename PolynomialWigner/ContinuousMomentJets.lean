import PolynomialWigner.GlobalJetMeasurability
import PolynomialWigner.ActualMomentJets

/-!
# Continuous families of actual high-moment derivatives

The grammar records continuity of every derivative of each jet atom.
Differentiation preserves this property by the product and conjugation rules,
so arbitrary high-moment derivative orders are continuous in the full tuple.
-/
noncomputable section
namespace PolynomialWigner

/-- A family of smooth-test expressions with continuous atom derivatives
when evaluated on the chosen parameter-dependent real coordinates. -/
inductive ContinuousTestFamily {Z : Type*} [TopologicalSpace Z] (x y : Z → ℝ) :
    (Z → SmoothTestExpression) → Prop
  | constant (c : Z → ℂ) (hc : Continuous c) : ContinuousTestFamily x y (fun z => .constant (c z))
  | atom (F : Z → BivariateSmoothJet) (p : ℕ × ℕ)
      (hF : ∀ q, Continuous (fun z => (F z).value q (x z) (y z))) :
      ContinuousTestFamily x y (fun z => .atom (F z) p)
  | add {e f : Z → SmoothTestExpression} (he : ContinuousTestFamily x y e)
      (hf : ContinuousTestFamily x y f) : ContinuousTestFamily x y (fun z => .add (e z) (f z))
  | mul {e f : Z → SmoothTestExpression} (he : ContinuousTestFamily x y e)
      (hf : ContinuousTestFamily x y f) : ContinuousTestFamily x y (fun z => .mul (e z) (f z))
  | conjugate {e : Z → SmoothTestExpression} (he : ContinuousTestFamily x y e) :
      ContinuousTestFamily x y (fun z => .conjugate (e z))

namespace ContinuousTestFamily
variable {Z : Type*} [TopologicalSpace Z] {x y : Z → ℝ}

theorem eval_continuous {e : Z → SmoothTestExpression} (he : ContinuousTestFamily x y e) :
    Continuous (fun z => SmoothTestExpression.eval (x z) (y z) (e z)) := by
  induction he with
  | constant c hc => exact hc
  | atom F p hF => exact hF p
  | add he hf ih ih' => exact ih.add ih'
  | mul he hf ih ih' => exact ih.mul ih'
  | conjugate he ih => exact Complex.continuous_conj.comp ih

/-- Differentiation only shifts atom indices and takes finite sums/products. -/
theorem differentiate {e : Z → SmoothTestExpression} (he : ContinuousTestFamily x y e) (b : Bool) :
    ContinuousTestFamily x y (fun z => SmoothTestExpression.differentiate b (e z)) := by
  induction he with
  | constant c hc => exact .constant (fun _ => 0) continuous_const
  | atom F p hF => exact .atom F _ hF
  | add he hf ih ih' => exact .add ih ih'
  | mul he hf ih ih' => exact .add (.mul ih hf) (.mul he ih')
  | conjugate he ih => exact .conjugate ih

theorem iterate_differentiate {e : Z → SmoothTestExpression}
    (he : ContinuousTestFamily x y e) (b : Bool) (m : ℕ) :
    ContinuousTestFamily x y (fun z => (SmoothTestExpression.differentiate b)^[m] (e z)) := by
  induction m with
  | zero => exact he
  | succ m ih =>
    simpa only [Function.iterate_succ_apply'] using ih.differentiate b

/-- Every mixed derivative of a continuous expression family is continuous. -/
theorem smoothJet_value_continuous {e : Z → SmoothTestExpression}
    (he : ContinuousTestFamily x y e) (q : ℕ × ℕ) :
    Continuous (fun z => (e z).smoothJet.value q (x z) (y z)) :=
  ((he.iterate_differentiate true q.2).iterate_differentiate false q.1).eval_continuous

theorem power {e : Z → SmoothTestExpression} (he : ContinuousTestFamily x y e) (m : ℕ) :
    ContinuousTestFamily x y (fun z => (e z).power m) := by
  induction m with
  | zero => exact .constant (fun _ => 1) continuous_const
  | succ m ih => exact .mul ih he

theorem sum {ι : Type*} (l : List ι) (e : ι → Z → SmoothTestExpression)
    (he : ∀ i ∈ l, ContinuousTestFamily x y (e i)) :
    ContinuousTestFamily x y (fun z => SmoothTestExpression.sum (l.map (fun i => e i z))) := by
  induction l with
  | nil => exact .constant (fun _ => 0) continuous_const
  | cons i l ih =>
    exact .add (he i (by simp)) (ih (fun j hj => he j (by simp [hj])))

/-- All mixed derivatives of the conjugate high-moment test inherit
continuity from the constituent resolvent jets. -/
theorem highMomentTest (F : Z → BivariateSmoothJet) (l : List (Z → BivariateSmoothJet)) (m : ℕ)
    (hF : ∀ q, Continuous (fun z => (F z).value q (x z) (y z)))
    (hl : ∀ G ∈ l, ∀ q, Continuous (fun z => (G z).value q (x z) (y z))) :
    ContinuousTestFamily x y (fun z => SmoothTestExpression.highMomentTest
      (F z) (l.map (fun G => G z)) m) := by
  apply ContinuousTestFamily.mul
  · exact .conjugate (.atom F (0,0) hF)
  · apply ContinuousTestFamily.power
    apply ContinuousTestFamily.add (.constant (fun _ => 1) continuous_const)
    have hh := ContinuousTestFamily.sum l
      (fun G z => SmoothTestExpression.mul (.atom (G z) (0,0)) (.conjugate (.atom (G z) (0,0))))
      (fun G hG => ContinuousTestFamily.mul (.atom G (0,0) (hl G hG))
        (.conjugate (.atom G (0,0) (hl G hG))))
    simpa only [List.map_map,Function.comp_def] using hh
end ContinuousTestFamily

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The genuine derivative family of the actual scalar high-moment test is
continuous on the entire entry space. -/
theorem continuous_actualHighMomentJet {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (a : EntryIndex k N) (q : ℕ × ℕ) :
    Continuous (fun z : EntryIndex k N → ℂ =>
      (actualHighMomentJet P p hP T l m a (fun j => z j)).value q (z a).re (z a).im) := by
  have h (S : TwoResolventTraceData d) (q : ℕ × ℕ) :
      Continuous (fun z : EntryIndex k N → ℂ =>
        (S.jet P p hP a (fun j => z j)).value q (z a).re (z a).im) :=
    P.continuous_hermitianTwoResolventJet p hP S.zs S.zt S.hs S.ht a _ _ q
  have hf := ContinuousTestFamily.highMomentTest
    (fun z : EntryIndex k N → ℂ => T.jet P p hP a (fun j => z j))
    (l.map (fun S z => S.jet P p hP a (fun j => z j))) m (h T)
    (by intro G hG; obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hG; exact h S)
  simpa only [actualHighMomentJet,List.map_map,Function.comp_def] using
    hf.smoothJet_value_continuous q

/-- Every actual derivative in the independent-entry cumulant expansion is
continuous, including derivatives of the conjugated high-moment test. -/
theorem continuous_actualEntryMomentDerivative {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (q : ℕ × ℕ) :
    Continuous (actualEntryMomentDerivative P p hP T l m φ v q) := by
  apply ContinuousTestFamily.smoothJet_value_continuous
  apply ContinuousTestFamily.mul
  · apply ContinuousTestFamily.atom
    intro q
    exact P.continuous_hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht v.1 _ _ q
  · apply ContinuousTestFamily.atom
    intro q
    exact continuous_actualHighMomentJet P p hP T l m v.1 q

/-- Measurability is a consequence of the proved global continuity; it is
not an additional assumption in applying the cumulant expansion. -/
theorem measurable_actualEntryMomentDerivative {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (q : ℕ × ℕ) :
    Measurable (actualEntryMomentDerivative P p hP T l m φ v q) :=
  (continuous_actualEntryMomentDerivative P p hP T l m φ v q).measurable

end PolynomialWigner
