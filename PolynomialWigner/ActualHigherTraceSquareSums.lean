import PolynomialWigner.ActualHigherTraceBounds

/-! Maximum and square-sum estimates for all genuine higher trace derivatives. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

section TwoBranches
variable {n A : Type*} [Fintype n] [NormedAddCommGroup A]

theorem two_branch_triple_square_sum (f : n → n → ℂ) (Y₀ Y₁ Z : Bool → Matrix n n A)
    (C Q : ℝ) (hQ : 0 ≤ Q) (hY₀ : ∀ v i j, ‖Y₀ v i j‖ ≤ Q)
    (hf : ∀ i j, ‖f i j‖ ≤ C*(localTripleCutNorm (Y₀ false) (Y₁ false) (Z false) i j+
      localTripleCutNorm (Y₀ true) (Y₁ true) (Z true) i j)) :
    (∑ i, ∑ j, ‖f i j‖^2) ≤ 32*C^2*((Fintype.card n : ℝ)+1)*
      (physicalBlockEnergy (Z false)+physicalBlockEnergy (Z true)+
        16*Q^2*(physicalBlockEnergy (Y₁ false)+physicalBlockEnergy (Y₁ true))) := by
  let B := fun v i j => localTripleCutNorm (Y₀ v) (Y₁ v) (Z v) i j
  have hb (v : Bool) : (∑ i, ∑ j, B v i j^2) ≤ 16*((Fintype.card n : ℝ)+1)*
      (physicalBlockEnergy (Z v)+16*Q^2*physicalBlockEnergy (Y₁ v)) := by
    have he (i j : n) : ‖(B v i j : ℂ)‖ = B v i j := by
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ B v i j from localTripleCutNorm_nonneg _ _ _ _ _)]
    have hh := local_triple_cut_square_sum_le (fun i j => (B v i j : ℂ))
      (Y₀ v) (Y₁ v) (Z v) 1 Q hQ (hY₀ v) (by intro i j; rw [he,one_mul])
    simpa only [he,one_pow,mul_one] using hh
  calc
    _ ≤ ∑ i, ∑ j, 2*C^2*(B false i j^2+B true i j^2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply (pow_le_pow_left₀ (norm_nonneg _) (hf i j) 2).trans
      have hs : (B false i j+B true i j)^2 ≤ 2*(B false i j^2+B true i j^2) := by
        nlinarith [sq_nonneg (B false i j-B true i j)]
      simpa only [mul_pow,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left hs (sq_nonneg C)
    _ = 2*C^2*((∑ i, ∑ j, B false i j^2)+(∑ i, ∑ j, B true i j^2)) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_add]
    _ ≤ 2*C^2*(16*((Fintype.card n : ℝ)+1)*(physicalBlockEnergy (Z false)+16*Q^2*physicalBlockEnergy (Y₁ false))+
        16*((Fintype.card n : ℝ)+1)*(physicalBlockEnergy (Z true)+16*Q^2*physicalBlockEnergy (Y₁ true))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb false) (hb true)) (by positivity)
    _ = _ := by ring

theorem two_branch_triple_diagonal_square_sum (f : n → ℂ) (Y₀ Y₁ Z : Bool → Matrix n n A)
    (C Q : ℝ) (hQ : 0 ≤ Q) (hY₀ : ∀ v i j, ‖Y₀ v i j‖ ≤ Q)
    (hf : ∀ i, ‖f i‖ ≤ C*(localTripleCutNorm (Y₀ false) (Y₁ false) (Z false) i i+
      localTripleCutNorm (Y₀ true) (Y₁ true) (Z true) i i)) :
    (∑ i, ‖f i‖^2) ≤ 64*C^2*(physicalBlockEnergy (Z false)+physicalBlockEnergy (Z true)+
      16*Q^2*(physicalBlockEnergy (Y₁ false)+physicalBlockEnergy (Y₁ true))) := by
  let B := fun v i j => localTripleCutNorm (Y₀ v) (Y₁ v) (Z v) i j
  have hb (v : Bool) : (∑ i, B v i i^2) ≤ 32*(physicalBlockEnergy (Z v)+16*Q^2*physicalBlockEnergy (Y₁ v)) := by
    have he (i j : n) : ‖(B v i j : ℂ)‖ = B v i j := by
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ B v i j from localTripleCutNorm_nonneg _ _ _ _ _)]
    have hh := diagonal_triple_cut_square_sum_le (fun i => (B v i i : ℂ))
      (Y₀ v) (Y₁ v) (Z v) 1 Q hQ (hY₀ v) (by intro i; rw [he,one_mul])
    simpa only [he,one_pow,mul_one] using hh
  calc
    _ ≤ ∑ i, 2*C^2*(B false i i^2+B true i i^2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2).trans
      have hs : (B false i i+B true i i)^2 ≤ 2*(B false i i^2+B true i i^2) := by
        nlinarith [sq_nonneg (B false i i-B true i i)]
      simpa only [mul_pow,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left hs (sq_nonneg C)
    _ = 2*C^2*((∑ i, B false i i^2)+(∑ i, B true i i^2)) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_add]
    _ ≤ 2*C^2*(32*(physicalBlockEnergy (Z false)+16*Q^2*physicalBlockEnergy (Y₁ false))+
        32*(physicalBlockEnergy (Z true)+16*Q^2*physicalBlockEnergy (Y₁ true))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb false) (hb true)) (by positivity)
    _ = _ := by ring

end TwoBranches

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace TwoResolventTraceData
variable {k d N : ℕ} (T : TwoResolventTraceData d) (P : Pencil k d)

/-- All positive trace derivative orders, restricted to upper off-diagonal entries. -/
def offDiagonalTraceDerivative (p : NCPolynomial k) (hP : P.Realizes p) (r : Fin k)
    (b : Bool) (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) (i j : Fin N) : ℂ :=
  if hij : i < j then
    let a : EntryIndex k N := (r,⟨(i,j),hij.le⟩)
    ((T.jet P p hP a (fun v => z v)).shift (if b then (0,1) else (1,0))).value q (z a).re (z a).im
  else 0

theorem offDiagonalTraceDerivative_local_bound (p : NCPolynomial k) (hP : P.Realizes p)
    (r : Fin k) (b : Bool) (q : ℕ × ℕ) (z : EntryIndex k N → ℂ)
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKr : ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M) (i j : Fin N) :
    ‖T.offDiagonalTraceDerivative P p hP r b q z i j‖ ≤
      ((N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ q)*
        T.localHigherTraceCutNorm P (hermitianMatricesFromEntries z) i j := by
  by_cases hij : i < j
  · let a : EntryIndex k N := (r,⟨(i,j),hij.le⟩)
    have he : replaceEntry a (z a) (fun v : OtherEntry a => z v) = z :=
      replaceEntry_original (fun j z => z j) a z
    have hh := T.jet_higher_trace_local_bound P p hP a (fun v => z v) (z a) b q M K hM hK hKr
      (by simpa only [he] using hG)
    simpa only [offDiagonalTraceDerivative,dif_pos hij,he] using hh
  · simp only [offDiagonalTraceDerivative,dif_neg hij,norm_zero]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (tripleCutConstant_nonneg M K _ q hM hK (norm_nonneg _)))
      (add_nonneg (localTripleCutNorm_nonneg _ _ _ _ _) (localTripleCutNorm_nonneg _ _ _ _ _))

/-- The higher-order branch of the actual trace square-sum estimate in (3.44). -/
theorem offDiagonalTraceDerivative_square_sum (p : NCPolynomial k) (hP : P.Realizes p)
    (r : Fin k) (b : Bool) (q : ℕ × ℕ) (z : EntryIndex k N → ℂ)
    (M K Q : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKr : ‖P.K r‖ ≤ K) (hQ : 0 ≤ Q)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hY : ∀ v i j, ‖T.cutPair P (hermitianMatricesFromEntries z) v false i j‖ ≤ Q) :
    let X := hermitianMatricesFromEntries z
    (∑ i, ∑ j, ‖T.offDiagonalTraceDerivative P p hP r b q z i j‖^2) ≤
      32*((N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ q)^2*((N : ℝ)+1)*
        (physicalBlockEnergy (T.cutTriple P X false)+physicalBlockEnergy (T.cutTriple P X true)+
          16*Q^2*(physicalBlockEnergy (T.cutPair P X false true)+physicalBlockEnergy (T.cutPair P X true true))) := by
  dsimp only
  simpa only [Fintype.card_fin] using two_branch_triple_square_sum
    (T.offDiagonalTraceDerivative P p hP r b q z)
    (fun v => T.cutPair P (hermitianMatricesFromEntries z) v false)
    (fun v => T.cutPair P (hermitianMatricesFromEntries z) v true)
    (T.cutTriple P (hermitianMatricesFromEntries z)) _ Q hQ hY
    (T.offDiagonalTraceDerivative_local_bound P p hP r b q z M K hM hK hKr hG)

/-- The actual trace derivatives have one inverse physical dimension and
only the triple/pair-square spectral scales, at every positive order. -/
theorem offDiagonalTraceDerivative_max (p : NCPolynomial k) (hP : P.Realizes p)
    (r : Fin k) (b : Bool) (q : ℕ × ℕ) (z : EntryIndex k N → ℂ)
    (M K Q R : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKr : ‖P.K r‖ ≤ K) (hQ : 0 ≤ Q)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hY : ∀ v c i j, ‖T.cutPair P (hermitianMatricesFromEntries z) v c i j‖ ≤ Q)
    (hZ : ∀ v i j, ‖T.cutTriple P (hermitianMatricesFromEntries z) v i j‖ ≤ R) (i j : Fin N) :
    ‖T.offDiagonalTraceDerivative P p hP r b q z i j‖ ≤
      ((N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ q)*(8*R+32*Q^2) := by
  have hB (v : Bool) : localTripleCutNorm (T.cutPair P (hermitianMatricesFromEntries z) v false)
      (T.cutPair P (hermitianMatricesFromEntries z) v true) (T.cutTriple P (hermitianMatricesFromEntries z) v) i j ≤
      4*R+16*Q^2 := by
    apply (add_le_add (twoSiteBlockNorm_le_four _ R (hZ v) i j)
      (mul_le_mul (twoSiteBlockNorm_le_four _ Q (hY v false) i j)
        (twoSiteBlockNorm_le_four _ Q (hY v true) i j) (twoSiteBlockNorm_nonneg _ _ _) (by positivity))).trans_eq
    ring
  apply (T.offDiagonalTraceDerivative_local_bound P p hP r b q z M K hM hK hKr hG i j).trans
  have hsum := (add_le_add (hB false) (hB true)).trans_eq (by ring : (4*R+16*Q^2)+(4*R+16*Q^2)=8*R+32*Q^2)
  exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (tripleCutConstant_nonneg M K _ q hM hK (norm_nonneg _)))

/-- Positive trace derivatives in diagonal entry blocks. -/
def diagonalTraceDerivative (p : NCPolynomial k) (hP : P.Realizes p) (r : Fin k)
    (b : Bool) (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) (i : Fin N) : ℂ :=
  let a : EntryIndex k N := (r,⟨(i,i),le_rfl⟩)
  ((T.jet P p hP a (fun v => z v)).shift (if b then (0,1) else (1,0))).value q (z a).re (z a).im

/-- The diagonal trace square sum retains its stronger scale at every order. -/
theorem diagonalTraceDerivative_square_sum (p : NCPolynomial k) (hP : P.Realizes p)
    (r : Fin k) (b : Bool) (q : ℕ × ℕ) (z : EntryIndex k N → ℂ)
    (M K Q : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKr : ‖P.K r‖ ≤ K) (hQ : 0 ≤ Q)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hY : ∀ v i j, ‖T.cutPair P (hermitianMatricesFromEntries z) v false i j‖ ≤ Q) :
    let X := hermitianMatricesFromEntries z
    (∑ i, ‖T.diagonalTraceDerivative P p hP r b q z i‖^2) ≤
      64*((N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ q)^2*
        (physicalBlockEnergy (T.cutTriple P X false)+physicalBlockEnergy (T.cutTriple P X true)+
          16*Q^2*(physicalBlockEnergy (T.cutPair P X false true)+physicalBlockEnergy (T.cutPair P X true true))) := by
  dsimp only
  apply two_branch_triple_diagonal_square_sum
    (T.diagonalTraceDerivative P p hP r b q z)
    (fun v => T.cutPair P (hermitianMatricesFromEntries z) v false)
    (fun v => T.cutPair P (hermitianMatricesFromEntries z) v true)
    (T.cutTriple P (hermitianMatricesFromEntries z)) _ Q hQ hY
  intro i
  let a : EntryIndex k N := (r,⟨(i,i),le_rfl⟩)
  have he : replaceEntry a (z a) (fun v : OtherEntry a => z v) = z :=
    replaceEntry_original (fun j z => z j) a z
  have hh := T.jet_higher_trace_local_bound P p hP a (fun v => z v) (z a) b q M K hM hK hKr
    (by simpa only [he] using hG)
  simpa only [diagonalTraceDerivative,localHigherTraceCutNorm,he] using hh

end TwoResolventTraceData
end PolynomialWigner
