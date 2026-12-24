import PolynomialWigner.HighMomentMonomials

/-! The actual differentiated coefficient/high-moment observable is a finite monomial sum. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Label `none` denotes the single coefficient; every other label is an
actual two-resolvent trace with its own spectral arguments and observables. -/
def actualMomentAtomJet {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (y : OtherEntry v.1 → ℂ) :
    Option (TwoResolventTraceData d) → BivariateSmoothJet
  | none => P.hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht v.1 y
      (physicalBlocks.symm (physicalLift T.Ba)) (physicalWordFunctional φ (physicalEntryDirection P.K v.1 v.2))
  | some S => S.jet P p hP v.1 y

/-- The zeroth polynomial is exactly the true coefficient times the true
high-moment test, so derivative uniqueness applies to every later order. -/
theorem actualEntryMomentJet_zero_polynomial {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (y : OtherEntry v.1 → ℂ) (x t : ℝ) :
    (actualEntryMomentJet P p hP T l m φ v y).value (0,0) x t =
      JetPolynomial.eval (actualMomentAtomJet P p hP T φ v y) x t (JetPolynomial.coefficientMoment T l m) := by
  rw [JetPolynomial.coefficientMoment,JetPolynomial.eval_mul,JetPolynomial.eval_atom,JetPolynomial.eval_traceMoment]
  simp only [Bool.false_eq_true,if_false,actualMomentAtomJet,List.map_map,Function.comp_def]
  change _ * (actualHighMomentJet P p hP T l m v.1 y).value (0,0) x t = _
  rw [actualHighMomentJet,SmoothTestExpression.highMomentTest_value]
  simp only [List.map_map,Function.comp_def,SmoothTestExpression.eval]

/-- Every derivative occurring in the actual cumulant expansion is a
finite sum of genuine differentiated trace factors with fixed labels. -/
theorem actualEntryMomentJet_eq_monomials {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (y : OtherEntry v.1 → ℂ) (q : ℕ × ℕ) (x t : ℝ) :
    (actualEntryMomentJet P p hP T l m φ v y).value q x t =
      JetPolynomial.eval (actualMomentAtomJet P p hP T φ v y) x t
        (JetPolynomial.mixed (JetPolynomial.coefficientMoment T l m) q) :=
  JetPolynomial.jet_eq_mixed _ _ _ (actualEntryMomentJet_zero_polynomial P p hP T l m φ v y) q x t

/-- The whole-tuple derivative used by the conditioned cumulant theorem
has the same finite monomial expansion at the original entry value. -/
theorem actualEntryMomentDerivative_eq_monomials {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) :
    actualEntryMomentDerivative P p hP T l m φ v q z =
      JetPolynomial.eval (actualMomentAtomJet P p hP T φ v (fun j => z j)) (z v.1).re (z v.1).im
        (JetPolynomial.mixed (JetPolynomial.coefficientMoment T l m) q) :=
  actualEntryMomentJet_eq_monomials P p hP T l m φ v (fun j => z j) q (z v.1).re (z v.1).im

/-- Undifferentiated scalar trace factors are independent of which entry
has been frozen, permitting them to be extracted from the physical sum. -/
theorem actualMomentAtomJet_trace_zero {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T S : TwoResolventTraceData d)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) :
    (actualMomentAtomJet P p hP T φ v (fun j => z j) (some S)).value (0,0) (z v.1).re (z v.1).im =
      S.matrixValue P (hermitianMatricesFromEntries z) := by
  have he : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  simp only [actualMomentAtomJet,S.jet_value,he]

end PolynomialWigner
