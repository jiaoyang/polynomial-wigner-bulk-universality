import PolynomialWigner.ActualCoefficientCutBounds

/-!
# Hilbert--Schmidt square sums of actual coefficient derivatives

The zeroth coefficient is forced off diagonal and has no repeated-site cost.
All higher mixed derivatives inherit the exact two-site local cut bound,
whose square sum costs at most one physical dimension. These are the two
cases of the first line of (3.44), before the regular Hilbert--Schmidt estimate.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- The scalar trace paired with one off-diagonal coordinate is controlled
by the two off-diagonal regular blocks alone. -/
theorem norm_physical_direction_trace_offdiagonal {k N : ℕ} {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] (K : Fin k → A) (a : EntryIndex k N)
    (ha : a.2.1.1 ≠ a.2.1.2) (b : Bool) (φ : A →L[ℂ] ℂ) (Y : Matrix (Fin N) (Fin N) A) :
    ‖φ (Matrix.trace (physicalEntryDirection K a b * Y))‖ ≤
      (‖φ‖*‖K a.1‖)*(‖Y a.2.1.1 a.2.1.2‖+‖Y a.2.1.2 a.2.1.1‖) := by
  have hb (i j : Fin N) : ‖φ (K a.1*Y i j)‖ ≤ (‖φ‖*‖K a.1‖)*‖Y i j‖ := by
    exact (φ.le_opNorm _).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (norm_mul_le (K a.1) (Y i j)) (norm_nonneg φ))
  unfold physicalEntryDirection
  rw [if_neg ha]
  cases b
  · have he := trace_real_coordinate_mul φ.toLinearMap (K a.1) Y a.2.1.1 a.2.1.2
    change φ (Matrix.trace (realCoordinate (K a.1) a.2.1.1 a.2.1.2*Y)) =
      φ (K a.1*Y a.2.1.2 a.2.1.1)+φ (K a.1*Y a.2.1.1 a.2.1.2) at he
    simp only [Bool.false_eq_true,if_false,he]
    exact (norm_add_le _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by ring))
  · have he := trace_imaginary_coordinate_mul φ.toLinearMap (K a.1) Y a.2.1.1 a.2.1.2
    change φ (Matrix.trace (imaginaryCoordinate (K a.1) a.2.1.1 a.2.1.2*Y)) =
      Complex.I*(φ (K a.1*Y a.2.1.2 a.2.1.1)-φ (K a.1*Y a.2.1.1 a.2.1.2)) at he
    simp only [if_true,he,norm_mul,Complex.norm_I,one_mul]
    exact (norm_sub_le _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by ring))

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

/-- All strictly upper physical pairs, with zero outside that index set. -/
def offDiagonalCoefficientDerivative (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (i j : Fin N) : ℂ :=
  if hij : i < j then
    let a : EntryIndex k N := (r,⟨(i,j),hij.le⟩)
    (P.physicalCoefficientJet p hP zs zt hs ht a b (fun v => z v) B φ).value q (z a).re (z a).im
  else 0

/-- Every actual coefficient derivative satisfies the local two-site cut bound. -/
theorem offDiagonalCoefficientDerivative_local_bound
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKr : ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M) (i j : Fin N) :
    ‖P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j‖ ≤
      ((N : ℝ)⁻¹ * coefficientCutConstant M K ‖φ‖ q) *
        twoSiteBlockNorm (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B) i j := by
  by_cases hij : i < j
  · let a : EntryIndex k N := (r,⟨(i,j),hij.le⟩)
    have he : replaceEntry a (z a) (fun v : OtherEntry a => z v) = z :=
      replaceEntry_original (fun j z => z j) a z
    have hh := P.physicalCoefficientJet_local_cut_bound p hP zs zt hs ht a b
      (fun v => z v) B φ q (z a) M K hM hK hKr (by simpa only [he] using hG)
    simpa only [offDiagonalCoefficientDerivative,dif_pos hij,he] using hh
  · simp only [offDiagonalCoefficientDerivative,dif_neg hij,norm_zero]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (coefficientCutConstant_nonneg M K ‖φ‖ q hM hK (norm_nonneg _))) (twoSiteBlockNorm_nonneg _ _ _)

/-- The first line of (3.44) for every positive order, from the actual mixed
jet and the regular-block Hilbert--Schmidt energy. -/
theorem offDiagonalCoefficientDerivative_square_sum
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKr : ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M) :
    (∑ i, ∑ j, ‖P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j‖^2) ≤
      ((N : ℝ)⁻¹ * coefficientCutConstant M K ‖φ‖ q)^2 *
        (8*((N : ℝ)+1)*physicalBlockEnergy (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B)) := by
  simpa only [Fintype.card_fin] using local_cut_square_sum_le
    (P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z)
    (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B) _
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (coefficientCutConstant_nonneg M K ‖φ‖ q hM hK (norm_nonneg _)))
    (P.offDiagonalCoefficientDerivative_local_bound p hP zs zt hs ht r b B φ q z M K hM hK hKr hG)

/-- At order zero the external direction forces both endpoints of the long
block to be different physical sites. -/
theorem offDiagonalCoefficientDerivative_zero_bound
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (z : EntryIndex k N → ℂ) (i j : Fin N) :
    let Y := P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B
    ‖P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ (0,0) z i j‖ ≤
      ((N : ℝ)⁻¹*(‖φ‖*‖P.K r‖))*(‖Y i j‖+‖Y j i‖) := by
  dsimp only
  by_cases hij : i < j
  · let a : EntryIndex k N := (r,⟨(i,j),hij.le⟩)
    have he : replaceEntry a (z a) (fun v : OtherEntry a => z v) = z :=
      replaceEntry_original (fun j z => z j) a z
    simp only [offDiagonalCoefficientDerivative,dif_pos hij]
    rw [P.physicalCoefficientJet_supported]
    simp only [SupportedResolventWord.mixedRegular,Function.iterate_zero,Function.id_def,
      SupportedResolventWord.eval]
    change ‖(N : ℂ)⁻¹ * φ (Matrix.trace (physicalEntryDirection P.K a b *
      P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries (replaceEntry a (z a) (fun v => z v))) B))‖ ≤ _
    rw [he,norm_mul,norm_inv,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (norm_physical_direction_trace_offdiagonal P.K a (ne_of_lt hij) b φ _)
      (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq (by ring)
  · simp only [offDiagonalCoefficientDerivative,dif_neg hij,norm_zero]
    positivity

/-- The zeroth coefficient square sum has no repeated-site dimension loss.
After inserting the regular energy estimate this is the `N⁻¹/²` improvement. -/
theorem offDiagonalCoefficientDerivative_zero_square_sum
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ) :
    (∑ i, ∑ j, ‖P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ (0,0) z i j‖^2) ≤
      4*((N : ℝ)⁻¹*(‖φ‖*‖P.K r‖))^2 *
        physicalBlockEnergy (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B) := by
  let Y := P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B
  let C := (N : ℝ)⁻¹*(‖φ‖*‖P.K r‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ i, ∑ j, 2*C^2*(‖Y i j‖^2+‖Y j i‖^2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hb := P.offDiagonalCoefficientDerivative_zero_bound p hP zs zt hs ht r b B φ z i j
      change ‖P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ (0,0) z i j‖ ≤
        C*(‖Y i j‖+‖Y j i‖) at hb
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
      have hh : (‖Y i j‖+‖Y j i‖)^2 ≤ 2*(‖Y i j‖^2+‖Y j i‖^2) := by
        nlinarith [sq_nonneg (‖Y i j‖-‖Y j i‖)]
      apply hsq.trans
      simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_left hh (sq_nonneg C)
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => ‖Y j i‖^2)]
      change 2*C^2*(physicalBlockEnergy Y+physicalBlockEnergy Y) = 4*C^2*physicalBlockEnergy Y
      ring

/-- The first half of (3.43): a maximum bound on the original regular
blocks gives the normalized maximum bound for every coefficient derivative. -/
theorem offDiagonalCoefficientDerivative_max_bound
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (M K Q : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKr : ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hY : ∀ i j, ‖P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B i j‖ ≤ Q)
    (i j : Fin N) :
    ‖P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j‖ ≤
      4*((N : ℝ)⁻¹ * coefficientCutConstant M K ‖φ‖ q)*Q := by
  apply (P.offDiagonalCoefficientDerivative_local_bound p hP zs zt hs ht r b B φ q z M K
    hM hK hKr hG i j).trans
  have hh : twoSiteBlockNorm (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B) i j ≤ 4*Q := by
    dsimp only [twoSiteBlockNorm]
    linarith [hY i i,hY i j,hY j i,hY j j]
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (coefficientCutConstant_nonneg M K ‖φ‖ q hM hK (norm_nonneg _)))).trans_eq (by ring)

/-- A diagonal entry has only one physical site, at every derivative order. -/
def diagonalCoefficientDerivative (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (i : Fin N) : ℂ :=
  let a : EntryIndex k N := (r,⟨(i,i),le_rfl⟩)
  (P.physicalCoefficientJet p hP zs zt hs ht a b (fun v => z v) B φ).value q (z a).re (z a).im

/-- The diagonal square sum retains the initial `N⁻¹/²` improvement at every
order, because no second site is repeated. -/
theorem diagonalCoefficientDerivative_square_sum
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hKr : ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M) :
    (∑ i, ‖P.diagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i‖^2) ≤
      (4*((N : ℝ)⁻¹ * coefficientCutConstant M K ‖φ‖ q))^2 *
        physicalBlockEnergy (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B) := by
  let Y := P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B
  let C := 4*((N : ℝ)⁻¹ * coefficientCutConstant M K ‖φ‖ q)
  have hb (i : Fin N) : ‖P.diagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i‖ ≤ C*‖Y i i‖ := by
    let a : EntryIndex k N := (r,⟨(i,i),le_rfl⟩)
    have he : replaceEntry a (z a) (fun v : OtherEntry a => z v) = z :=
      replaceEntry_original (fun j z => z j) a z
    have hh := P.physicalCoefficientJet_local_cut_bound p hP zs zt hs ht a b
      (fun v => z v) B φ q (z a) M K hM hK hKr (by simpa only [he] using hG)
    apply hh.trans_eq
    simp only [he,twoSiteBlockNorm]
    dsimp only [C,Y,a]
    ring
  calc
    _ ≤ ∑ i, C^2*‖Y i i‖^2 := Finset.sum_le_sum (fun i _ => by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
    _ = C^2*(∑ i, ‖Y i i‖^2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (diagonal_block_square_sum_le Y) (sq_nonneg C)

end Pencil
end PolynomialWigner
