import PolynomialWigner.ActualHigherTraceCuts

/-! Dimension-free local cut bounds for every actual positive trace derivative. -/
noncomputable section
set_option maxHeartbeats 600000
namespace PolynomialWigner
namespace ThreeResolventWord

theorem boundConstant_mono (M D M' D' : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hMM : M ≤ M') (hDD : D ≤ D') (e : ThreeResolventWord) :
    boundConstant M D e ≤ boundConstant M' D' e := by
  induction e with
  | single s => exact hMM
  | pair b => exact le_rfl
  | triple => exact le_rfl
  | add e f he hf => exact add_le_add he hf
  | join b e f he hf =>
    exact mul_le_mul (mul_le_mul hDD he (boundConstant_nonneg _ _ hM hD e) (hD.trans hDD))
      hf (boundConstant_nonneg _ _ hM hD f)
      (mul_nonneg (hD.trans hDD) (boundConstant_nonneg _ _ (hM.trans hMM) (hD.trans hDD) e))

end ThreeResolventWord

/-- Every block with two endpoints in the selected pair is in the local budget. -/
theorem norm_block_le_twoSiteBlockNorm {n A : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup A] (Y : Matrix n n A) (i j u v : n)
    (hu : u ∈ ({i,j} : Finset n)) (hv : v ∈ ({i,j} : Finset n)) :
    ‖Y u v‖ ≤ twoSiteBlockNorm Y i j := by
  have h1 := norm_nonneg (Y i i)
  have h2 := norm_nonneg (Y i j)
  have h3 := norm_nonneg (Y j i)
  have h4 := norm_nonneg (Y j j)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    dsimp only [twoSiteBlockNorm] <;> nlinarith

/-- The finite derivative constant is independent of the physical dimension. -/
def tripleCutConstant (M K P₀ : ℝ) (q : ℕ × ℕ) : ℝ :=
  4*P₀*(2*K)*ThreeResolventWord.boundConstant M (8*K) (ThreeResolventWord.mixedTriple q)

theorem tripleCutConstant_nonneg (M K P₀ : ℝ) (q : ℕ × ℕ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P₀) : 0 ≤ tripleCutConstant M K P₀ q := by
  exact mul_nonneg (by positivity) (ThreeResolventWord.boundConstant_nonneg _ _ hM (by positivity) _)

/-- Closing a differentiated triple word with an actual coordinate direction
preserves its local triple-plus-pair-product bound and exact N normalization. -/
theorem norm_physical_triple_cut_le {k N : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (K₀ : Fin k → A) (a : EntryIndex k N) (b : Bool) (φ : A →L[ℂ] ℂ)
    (G : Fin 3 → Matrix (Fin N) (Fin N) A) (Y : Bool → Matrix (Fin N) (Fin N) A)
    (Z : Matrix (Fin N) (Fin N) A) (q : ℕ × ℕ) (M K : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hKa : ‖K₀ a.1‖ ≤ K)
    (hG : ∀ s i j, ‖G s i j‖ ≤ M) :
    ‖(N : ℂ)⁻¹*φ (Matrix.trace (physicalEntryDirection K₀ a b *
      ThreeResolventWord.eval G Y Z (fun c => physicalEntryDirection K₀ a c)
        (ThreeResolventWord.mixedTriple q)))‖ ≤
      ((N : ℝ)⁻¹*tripleCutConstant M K ‖φ‖ q)*
        localTripleCutNorm (Y false) (Y true) Z a.2.1.1 a.2.1.2 := by
  let S : Finset (Fin N) := {a.2.1.1,a.2.1.2}
  let Q := localTripleCutNorm (Y false) (Y true) Z a.2.1.1 a.2.1.2
  have hQ : 0 ≤ Q := localTripleCutNorm_nonneg _ _ _ _ _
  have hU (c : Bool) (i j : Fin N) : ‖physicalEntryDirection K₀ a c i j‖ ≤ 2*K :=
    (norm_physicalEntryDirection_le K₀ a c i j).trans (mul_le_mul_of_nonneg_left hKa (by norm_num))
  have hc : (S.card : ℝ) ≤ 2 := by
    have hh : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast hh
  have hc0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hc2 : (S.card : ℝ)^2 ≤ 4 := by nlinarith
  have hbc := ThreeResolventWord.boundConstant_mono M ((S.card : ℝ)^2*(2*K)) M (8*K)
    hM (by positivity) le_rfl (by nlinarith [mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 2*K by positivity)])
    (ThreeResolventWord.mixedTriple q)
  have hw (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) :=
    ThreeResolventWord.norm_mixedTriple_restricted q G Y Z (fun c => physicalEntryDirection K₀ a c)
      S M (2*K) (twoSiteBlockNorm (Y false) a.2.1.1 a.2.1.2)
      (twoSiteBlockNorm (Y true) a.2.1.1 a.2.1.2) (twoSiteBlockNorm Z a.2.1.1 a.2.1.2)
      hM (by positivity) (twoSiteBlockNorm_nonneg _ _ _) (twoSiteBlockNorm_nonneg _ _ _)
      (twoSiteBlockNorm_nonneg _ _ _) (fun s i _ j _ => hG s i j)
      (fun i hi j hj => norm_block_le_twoSiteBlockNorm _ _ _ _ _ hi hj)
      (fun i hi j hj => norm_block_le_twoSiteBlockNorm _ _ _ _ _ hi hj)
      (fun i hi j hj => norm_block_le_twoSiteBlockNorm _ _ _ _ _ hi hj)
      (fun c i j hij => physicalEntryDirection_supported K₀ a c i j hij) hU i hi j hj
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_supported_direction_trace_le φ _ _ S
    (physicalEntryDirection_supported K₀ a b) (2*K) _ (by positivity) (hU b) hw)
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans
  change (N : ℝ)⁻¹*((S.card : ℝ)^2*‖φ‖*(2*K)*
    (ThreeResolventWord.boundConstant M ((S.card : ℝ)^2*(2*K)) (ThreeResolventWord.mixedTriple q)*Q)) ≤ _
  calc
    _ = ((N : ℝ)⁻¹*((S.card : ℝ)^2*‖φ‖*(2*K)*
      ThreeResolventWord.boundConstant M ((S.card : ℝ)^2*(2*K)) (ThreeResolventWord.mixedTriple q)))*Q := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hQ
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg N))
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 (norm_nonneg φ)) (by positivity))
        hbc (ThreeResolventWord.boundConstant_nonneg _ _ hM (by positivity) _) (by positivity)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace TwoResolventTraceData
variable {k d N : ℕ} (T : TwoResolventTraceData d) (P : Pencil k d)

def cutPair (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (v c : Bool) :
    Matrix (Fin N) (Fin N) (InternalMatrix d) :=
  if c then P.physicalResolvent (T.cutSpectral v 1) X*physicalLift (T.cutRight v)*P.physicalResolvent (T.cutSpectral v 2) X
  else P.physicalResolvent (T.cutSpectral v 0) X*physicalLift (T.cutLeft v)*P.physicalResolvent (T.cutSpectral v 1) X

def cutTriple (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (v : Bool) :
    Matrix (Fin N) (Fin N) (InternalMatrix d) :=
  P.physicalResolvent (T.cutSpectral v 0) X*physicalLift (T.cutLeft v)*P.physicalResolvent (T.cutSpectral v 1) X*
    physicalLift (T.cutRight v)*P.physicalResolvent (T.cutSpectral v 2) X

def localHigherTraceCutNorm (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ℝ :=
  localTripleCutNorm (T.cutPair P X false false) (T.cutPair P X false true) (T.cutTriple P X false) i j+
    localTripleCutNorm (T.cutPair P X true false) (T.cutPair P X true true) (T.cutTriple P X true) i j

/-- Every genuine positive-order trace derivative obeys the same local cut
budget. The derivative order changes only the finite dimension-free constant. -/
theorem jet_higher_trace_local_bound (p : NCPolynomial k) (hP : P.Realizes p)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ) (x : ℂ) (b : Bool) (q : ℕ × ℕ)
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKa : ‖P.K a.1‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries (replaceEntry a x y)) i j‖ ≤ M) :
    ‖((T.jet P p hP a y).shift (if b then (0,1) else (1,0))).value q x.re x.im‖ ≤
      ((N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ q)*
        T.localHigherTraceCutNorm P (hermitianMatricesFromEntries (replaceEntry a x y)) a.2.1.1 a.2.1.2 := by
  let X := hermitianMatricesFromEntries (replaceEntry a x y)
  have hgc (v : Bool) (s : Fin 3) (i j : Fin N) : ‖P.physicalResolvent (T.cutSpectral v s) X i j‖ ≤ M := by
    cases v
    · by_cases hs : s = 1
      · simpa only [cutSpectral,hs,if_true,Bool.false_eq_true,if_false] using hG true i j
      · simpa only [cutSpectral,hs,if_false,Bool.false_eq_true] using hG false i j
    · by_cases hs : s = 1
      · simpa only [cutSpectral,hs,if_true,Bool.false_eq_true,if_false] using hG false i j
      · simpa only [cutSpectral,hs,if_false,if_true] using hG true i j
  have hv (v : Bool) := norm_physical_triple_cut_le P.K a b (internalTraceFunctional d)
    (fun s => P.physicalResolvent (T.cutSpectral v s) X) (T.cutPair P X v) (T.cutTriple P X v)
    q M K hM hK hKa (hgc v)
  rw [T.jet_higher_trace_cut]
  simp only [mul_add,Matrix.trace_add,map_add]
  apply (norm_add_le _ _).trans
  exact (add_le_add (hv false) (hv true)).trans_eq (by
    dsimp only [localHigherTraceCutNorm]
    ring)

end TwoResolventTraceData
end PolynomialWigner
