import PolynomialWigner.ActualFullCoefficientCuts

/-! Genuine scalar trace cuts over the complete independent-entry family. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The order after adding one derivative in a chosen real coordinate. -/
def raisedTraceOrder (b : Bool) (q : ℕ × ℕ) : ℕ × ℕ :=
  if b then (q.1,q.2+1) else (q.1+1,q.2)

theorem exists_raisedTraceOrder (q : ℕ × ℕ) (hq : 0 < q.1+q.2) :
    ∃ b r, raisedTraceOrder b r = q ∧ r.1+r.2+1=q.1+q.2 := by
  by_cases hq1 : q.1=0
  · refine ⟨true,(0,q.2-1),?_,?_⟩
    · apply Prod.ext <;> simp only [raisedTraceOrder,if_true] <;> omega
    · simp only; omega
  · refine ⟨false,(q.1-1,q.2),?_,?_⟩
    · apply Prod.ext <;> simp only [raisedTraceOrder,Bool.false_eq_true,if_false] <;> omega
    · simp only; omega

/-- First scalar-trace derivatives are initial cuts, including diagonal entries. -/
theorem actualTraceDerivative_first_cut {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (b : Bool)
    (z : EntryIndex k N → ℂ) (K : ℝ) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (v : EntryIndex k N × Bool) :
    let Y := T.firstTraceCut P (hermitianMatricesFromEntries z)
    ‖actualTraceDerivative P p hP T (if b then (0,1) else (1,0)) z v‖ ≤
      ((N : ℝ)⁻¹*(‖internalTraceFunctional d‖*K))*(‖Y v.1.2.1.1 v.1.2.1.2‖+‖Y v.1.2.1.2 v.1.2.1.1‖) := by
  dsimp only
  have he : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  unfold actualTraceDerivative entryJetObservable
  rw [T.jet_first_trace_cut,he,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_physical_direction_trace_all P.K v.1 b (internalTraceFunctional d) _)
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans
  have hh := mul_le_mul_of_nonneg_left (hKs v.1.1) (norm_nonneg (internalTraceFunctional d))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity))
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
  ring

/-- The full first trace square sum retains the initial dimension gain. -/
theorem actualTraceDerivative_first_square_sum {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (b : Bool)
    (z : EntryIndex k N → ℂ) (K : ℝ) (hKs : ∀ r, ‖P.K r‖ ≤ K) :
    (∑ v, ‖actualTraceDerivative P p hP T (if b then (0,1) else (1,0)) z v‖^2) ≤
      8*(k : ℝ)*((N : ℝ)⁻¹*(‖internalTraceFunctional d‖*K))^2*
        physicalBlockEnergy (T.firstTraceCut P (hermitianMatricesFromEntries z)) :=
  entry_coordinate_initial_square_sum _ _ _ (actualTraceDerivative_first_cut P p hP T b z K hKs)

/-- The matching first derivative uses each coordinate's own real or imaginary direction. -/
theorem actualTraceDerivative_matching_first_square_sum {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (z : EntryIndex k N → ℂ) (K : ℝ) (hKs : ∀ r, ‖P.K r‖ ≤ K) :
    (∑ v : EntryIndex k N × Bool, ‖actualTraceDerivative P p hP T (if v.2 then (0,1) else (1,0)) z v‖^2) ≤
      8*(k : ℝ)*((N : ℝ)⁻¹*(‖internalTraceFunctional d‖*K))^2*
        physicalBlockEnergy (T.firstTraceCut P (hermitianMatricesFromEntries z)) :=
  entry_coordinate_initial_square_sum _ _ _ (fun v => actualTraceDerivative_first_cut P p hP T v.2 z K hKs v)

/-- Every positive actual scalar derivative has the exact two-branch local cut. -/
theorem actualTraceDerivative_local {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (b : Bool) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (M K : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M) (v : EntryIndex k N × Bool) :
    ‖actualTraceDerivative P p hP T (raisedTraceOrder b q) z v‖ ≤
      ((N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ q)*
        T.localHigherTraceCutNorm P (hermitianMatricesFromEntries z) v.1.2.1.1 v.1.2.1.2 := by
  have he : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  have hh := T.jet_higher_trace_local_bound P p hP v.1 (fun j => z j) (z v.1) b q M K hM hK
    (hKs v.1.1) (by simpa only [he] using hG)
  cases b <;> simpa only [actualTraceDerivative,entryJetObservable,raisedTraceOrder,
    BivariateSmoothJet.shift,Bool.false_eq_true,if_false,if_true,zero_add,Nat.add_comm,he] using hh

/-- The full square sum for any positive derivative, with a single repeated-site cost. -/
theorem actualTraceDerivative_square_sum {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (b : Bool) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (M K Q : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hKs : ∀ r, ‖P.K r‖ ≤ K) (hQ : 0 ≤ Q)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hY : ∀ w i j, ‖T.cutPair P (hermitianMatricesFromEntries z) w false i j‖ ≤ Q) :
    let X := hermitianMatricesFromEntries z
    (∑ v, ‖actualTraceDerivative P p hP T (raisedTraceOrder b q) z v‖^2) ≤
      64*(k : ℝ)*((N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ q)^2*((N : ℝ)+1)*
        (physicalBlockEnergy (T.cutTriple P X false)+physicalBlockEnergy (T.cutTriple P X true)+
          16*Q^2*(physicalBlockEnergy (T.cutPair P X false true)+physicalBlockEnergy (T.cutPair P X true true))) := by
  dsimp only
  exact entry_coordinate_triple_square_sum
    (actualTraceDerivative P p hP T (raisedTraceOrder b q) z)
    (fun w => T.cutPair P (hermitianMatricesFromEntries z) w false)
    (fun w => T.cutPair P (hermitianMatricesFromEntries z) w true)
    (T.cutTriple P (hermitianMatricesFromEntries z))
    ((N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ q) Q hQ hY
    (actualTraceDerivative_local P p hP T b q z M K hM hK hKs hG)

/-- Every positive scalar-trace derivative is controlled by ordinary pair
and triple block maxima, with no derivative-size assumption. -/
theorem actualTraceDerivative_max {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (b : Bool) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (M K Q R : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hY : ∀ w c i j, ‖T.cutPair P (hermitianMatricesFromEntries z) w c i j‖ ≤ Q)
    (hZ : ∀ w i j, ‖T.cutTriple P (hermitianMatricesFromEntries z) w i j‖ ≤ R)
    (v : EntryIndex k N × Bool) :
    ‖actualTraceDerivative P p hP T (raisedTraceOrder b q) z v‖ ≤
      ((N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ q)*(8*R+32*Q^2) := by
  let X := hermitianMatricesFromEntries z
  have hb (w : Bool) : localTripleCutNorm (T.cutPair P X w false) (T.cutPair P X w true)
      (T.cutTriple P X w) v.1.2.1.1 v.1.2.1.2 ≤ 4*R+16*Q^2 := by
    unfold localTripleCutNorm
    apply (add_le_add (twoSiteBlockNorm_le_four _ R (hZ w) _ _)
      (mul_le_mul (twoSiteBlockNorm_le_four _ Q (hY w false) _ _)
        (twoSiteBlockNorm_le_four _ Q (hY w true) _ _) (twoSiteBlockNorm_nonneg _ _ _) ?_)).trans_eq
    · ring
    · exact (twoSiteBlockNorm_nonneg (T.cutPair P X w false) v.1.2.1.1 v.1.2.1.2).trans
        (twoSiteBlockNorm_le_four _ Q (hY w false) v.1.2.1.1 v.1.2.1.2)
  apply (actualTraceDerivative_local P p hP T b q z M K hM hK hKs hG v).trans
  have hh := (add_le_add (hb false) (hb true)).trans_eq (by ring : (4*R+16*Q^2)+(4*R+16*Q^2)=8*R+32*Q^2)
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (tripleCutConstant_nonneg M K _ q hM hK (norm_nonneg _)))

end PolynomialWigner
