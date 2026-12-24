import PolynomialWigner.FullEntryCutSums

/-! Actual coefficient cuts over every independent Wigner entry coordinate. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- One coordinate pairs only the two opposite blocks, also on the diagonal. -/
theorem norm_physical_direction_trace_all {k N : ℕ} {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] (K : Fin k → A) (a : EntryIndex k N)
    (b : Bool) (φ : A →L[ℂ] ℂ) (Y : Matrix (Fin N) (Fin N) A) :
    ‖φ (Matrix.trace (physicalEntryDirection K a b * Y))‖ ≤
      (‖φ‖*‖K a.1‖)*(‖Y a.2.1.1 a.2.1.2‖+‖Y a.2.1.2 a.2.1.1‖) := by
  by_cases ha : a.2.1.1 = a.2.1.2
  · unfold physicalEntryDirection
    rw [if_pos ha]
    cases b
    · simp only [Bool.false_eq_true,if_false,trace_coordinate_mul,ha]
      apply (φ.le_opNorm _).trans
      apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg φ)).trans
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg φ) (norm_nonneg (K a.1)))
        (norm_nonneg (Y a.2.1.2 a.2.1.2))]
    · simp only [if_true,zero_mul,Matrix.trace_zero,map_zero,norm_zero]
      positivity
  · exact norm_physical_direction_trace_offdiagonal K a ha b φ Y

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The actual coefficient derivative has its four-block cut bound at the
original tuple, for every diagonal and off-diagonal independent entry. -/
theorem actualCoefficientDerivative_local {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) (M K : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M) (v : EntryIndex k N × Bool) :
    ‖actualCoefficientDerivative P p hP T φ q z v‖ ≤
      ((N : ℝ)⁻¹*Pencil.coefficientCutConstant M K ‖φ‖ q)*
        twoSiteBlockNorm (P.physicalTwoResolvent T.zs T.zt (hermitianMatricesFromEntries z) T.Ba)
          v.1.2.1.1 v.1.2.1.2 := by
  have he : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  simpa only [actualCoefficientDerivative,entryJetObservable,he] using
    P.physicalCoefficientJet_local_cut_bound p hP T.zs T.zt T.hs T.ht v.1 v.2
      (fun j => z j) T.Ba φ q (z v.1) M K hM hK (hKs v.1.1) (by simpa only [he] using hG)

/-- The initial coefficient cut has only the two opposite regular blocks. -/
theorem actualCoefficientDerivative_zero_cut {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (z : EntryIndex k N → ℂ) (K : ℝ) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (v : EntryIndex k N × Bool) :
    let Y := P.physicalTwoResolvent T.zs T.zt (hermitianMatricesFromEntries z) T.Ba
    ‖actualCoefficientDerivative P p hP T φ (0,0) z v‖ ≤
      ((N : ℝ)⁻¹*(‖φ‖*K))*(‖Y v.1.2.1.1 v.1.2.1.2‖+‖Y v.1.2.1.2 v.1.2.1.1‖) := by
  dsimp only
  have he : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  unfold actualCoefficientDerivative entryJetObservable
  rw [P.physicalCoefficientJet_supported]
  simp only [SupportedResolventWord.mixedRegular,Function.iterate_zero,Function.id_def,
    SupportedResolventWord.eval,he,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_physical_direction_trace_all P.K v.1 v.2 φ _)
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans
  have hh := mul_le_mul_of_nonneg_left (hKs v.1.1) (norm_nonneg φ)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity))
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
  ring

/-- The full zeroth coefficient square sum, with the initial dimension gain. -/
theorem actualCoefficientDerivative_zero_square_sum {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (z : EntryIndex k N → ℂ) (K : ℝ) (hKs : ∀ r, ‖P.K r‖ ≤ K) :
    (∑ v, ‖actualCoefficientDerivative P p hP T φ (0,0) z v‖^2) ≤
      8*(k : ℝ)*((N : ℝ)⁻¹*(‖φ‖*K))^2*
        physicalBlockEnergy (P.physicalTwoResolvent T.zs T.zt (hermitianMatricesFromEntries z) T.Ba) :=
  entry_coordinate_initial_square_sum _ _ _ (actualCoefficientDerivative_zero_cut P p hP T φ z K hKs)

/-- The full coefficient square sum at every order from the actual long-word energy. -/
theorem actualCoefficientDerivative_square_sum {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) (M K : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M) :
    (∑ v, ‖actualCoefficientDerivative P p hP T φ q z v‖^2) ≤
      16*(k : ℝ)*((N : ℝ)⁻¹*Pencil.coefficientCutConstant M K ‖φ‖ q)^2*((N : ℝ)+1)*
        physicalBlockEnergy (P.physicalTwoResolvent T.zs T.zt (hermitianMatricesFromEntries z) T.Ba) :=
  entry_coordinate_local_square_sum _ _ _ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Pencil.coefficientCutConstant_nonneg M K ‖φ‖ q hM hK (norm_nonneg φ)))
    (actualCoefficientDerivative_local P p hP T φ q z M K hM hK hKs hG)

/-- The full coefficient maximum follows from the actual pair-block maximum. -/
theorem actualCoefficientDerivative_max {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) (M K Q : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hY : ∀ i j, ‖P.physicalTwoResolvent T.zs T.zt (hermitianMatricesFromEntries z) T.Ba i j‖ ≤ Q)
    (v : EntryIndex k N × Bool) :
    ‖actualCoefficientDerivative P p hP T φ q z v‖ ≤
      4*((N : ℝ)⁻¹*Pencil.coefficientCutConstant M K ‖φ‖ q)*Q := by
  apply (actualCoefficientDerivative_local P p hP T φ q z M K hM hK hKs hG v).trans
  exact (mul_le_mul_of_nonneg_left (twoSiteBlockNorm_le_four _ Q hY _ _)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Pencil.coefficientCutConstant_nonneg M K ‖φ‖ q hM hK (norm_nonneg φ)))).trans_eq (by ring)

end PolynomialWigner
