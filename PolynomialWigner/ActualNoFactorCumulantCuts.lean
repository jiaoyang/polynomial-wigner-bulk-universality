import PolynomialWigner.ActualThirdCumulantCuts

/-! The actual coefficient-only higher-cumulant channel over every independent
physical coordinate, including diagonal entries and real/imaginary directions. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- The dependent upper-triangular sum, split at the strict diagonal. -/
theorem sum_upper_triangular_dependent {n A : Type*} [Fintype n] [LinearOrder n]
    [DecidableEq n] [AddCommMonoid A] (f : {ij : n × n // ij.1 ≤ ij.2} → A) :
    (∑ a, f a) =
      (∑ i, ∑ j, if h : i < j then f ⟨(i,j),h.le⟩ else 0) + ∑ i, f ⟨(i,i),le_rfl⟩ := by
  classical
  have hh := sum_upper_triangular
    (fun i j => if h : i ≤ j then f ⟨(i,j),h⟩ else 0) (fun i => f ⟨(i,i),le_rfl⟩)
  calc
    _ = (∑ a : {ij : n × n // ij.1 ≤ ij.2},
        if a.1.1=a.1.2 then f ⟨(a.1.1,a.1.1),le_rfl⟩
        else if h : a.1.1 ≤ a.1.2 then f ⟨(a.1.1,a.1.2),h⟩ else 0) := by
      apply Finset.sum_congr rfl
      rintro ⟨⟨i,j⟩,hij⟩ _
      dsimp only
      by_cases h : i=j
      · subst j; simp
      · simp [h,hij]
    _ = _ := hh.trans (by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i<j
      · simp [hij,hij.le]
      · simp [hij])

/-- Exact reindexing of every independent coordinate and both real directions. -/
theorem sum_entry_coordinates {k N : ℕ} {A : Type*} [AddCommMonoid A]
    (F : EntryIndex k N × Bool → A) :
    (∑ v, F v) = ∑ r, ∑ b : Bool,
      ((∑ i, ∑ j, if h : i<j then F ((r,⟨(i,j),h.le⟩),b) else 0) +
        ∑ i, F ((r,⟨(i,i),le_rfl⟩),b)) := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact sum_upper_triangular_dependent (fun a => F ((r,a),b))

/-- Extend an independent-coordinate coefficient to all ordered pairs. -/
def upperCoordinateWeight {k N : ℕ} (κ : EntryIndex k N × Bool → ℂ)
    (r : Fin k) (b : Bool) (i j : Fin N) : ℂ :=
  if h : i ≤ j then κ ((r,⟨(i,j),h⟩),b) else 0

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

/-- Actual mixed coefficient derivatives at the original entry tuple. -/
def entryCoefficientDerivative (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (q : ℕ × ℕ) (z : EntryIndex k N → ℂ) (v : EntryIndex k N × Bool) : ℂ :=
  (P.physicalCoefficientJet p hP zs zt hs ht v.1 v.2 (fun j => z j) B φ).value q
    (z v.1).re (z v.1).im

/-- Diagonal cuts are summed without a repeated-site dimension cost. -/
theorem diagonalCoefficientDerivative_weighted_sum
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (κ : Fin N → ℂ) (Cκ M K n : ℝ)
    (hCκ : 0 ≤ Cκ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hn : 0 ≤ n)
    (hcard : (N : ℝ) ≤ n^2) (hKr : ‖P.K r‖ ≤ K) (hκ : ∀ i, ‖κ i‖ ≤ Cκ)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M) :
    ‖∑ i, κ i*P.diagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i‖ ≤
      Cκ*(4*((N : ℝ)⁻¹*coefficientCutConstant M K ‖φ‖ q))*n*
        Real.sqrt (physicalBlockEnergy
          (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B)) := by
  let Y := P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B
  let C := 4*((N : ℝ)⁻¹*coefficientCutConstant M K ‖φ‖ q)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
      (coefficientCutConstant_nonneg M K ‖φ‖ q hM hK (norm_nonneg _)))
  have hE : 0 ≤ physicalBlockEnergy Y := by
    unfold physicalBlockEnergy
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hf : (∑ i, ‖P.diagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i‖^2) ≤
      (C*Real.sqrt (physicalBlockEnergy Y))^2 := by
    rw [mul_pow,Real.sq_sqrt hE]
    exact P.diagonalCoefficientDerivative_square_sum p hP zs zt hs ht r b B φ q z M K hM hK hKr hG
  have hh := weighted_pair_sum_norm_le κ
    (P.diagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z) (fun _ => 1)
    Cκ (C*Real.sqrt (physicalBlockEnergy Y)) n hCκ (by positivity) hn hκ hf
    (by simpa using hcard)
  simp only [mul_one] at hh
  exact hh.trans_eq (by dsimp [C,Y]; ring)

/-- The diagonal coefficient-only channel, for every cumulant order at least three. -/
theorem diagonalCoefficientDerivative_no_factor_scale
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ) (hq : 2 ≤ q.1+q.2)
    (z : EntryIndex k N → ℂ) (κ : Fin N → ℂ) (Cκ M K CY n η Z : ℝ)
    (hCκ : 0 ≤ Cκ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCY : 0 ≤ CY)
    (hn : 1 ≤ n) (hN : (N : ℝ)=n^2) (hη : 0 < η) (hηone : η ≤ 1)
    (hKr : ‖P.K r‖ ≤ K) (hκ : ∀ i, ‖κ i‖ ≤ Cκ/n^(q.1+q.2+1))
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hY : Real.sqrt (physicalBlockEnergy
      (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B)) ≤ CY*n/η*Real.sqrt Z) :
    ‖∑ i, κ i*P.diagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i‖ ≤
      (4*Cκ*coefficientCutConstant M K ‖φ‖ q*CY)*Real.sqrt Z/(n^2*η*Real.sqrt η) := by
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hC := coefficientCutConstant_nonneg M K ‖φ‖ q hM hK (norm_nonneg _)
  have hκ3 (i : Fin N) : ‖κ i‖ ≤ Cκ/n^3 :=
    (hκ i).trans (div_le_div_of_nonneg_left hCκ (by positivity)
      (pow_le_pow_right₀ hn (by omega)))
  have hh := P.diagonalCoefficientDerivative_weighted_sum p hP zs zt hs ht r b B φ q z κ
    (Cκ/n^3) M K n (by positivity) hM hK hnpos.le hN.le hKr hκ3 hG
  apply hh.trans
  calc
    _ ≤ (Cκ/n^3)*(4*((N : ℝ)⁻¹*coefficientCutConstant M K ‖φ‖ q))*n*(CY*n/η*Real.sqrt Z) :=
      mul_le_mul_of_nonneg_left hY (by positivity)
    _ = (4*Cκ*coefficientCutConstant M K ‖φ‖ q*CY)*Real.sqrt Z/(n^3*η) := by
      rw [hN]
      field_simp [ne_of_gt hnpos,ne_of_gt hη]
      <;> ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hs : Real.sqrt η ≤ n :=
        (Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using hηone⟩).trans hn
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ n^2*η by positivity)]

/-- Square/card summation handles every coefficient derivative of order at least three. -/
theorem offDiagonalCoefficientDerivative_higher_no_factor_scale
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ) (hq : 3 ≤ q.1+q.2)
    (z : EntryIndex k N → ℂ) (κ : Matrix (Fin N) (Fin N) ℂ) (Cκ M K CY n η Z : ℝ)
    (hCκ : 0 ≤ Cκ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCY : 0 ≤ CY)
    (hn : 1 ≤ n) (hN : (N : ℝ)=n^2) (hη : 0 < η) (hηone : η ≤ 1)
    (hKr : ‖P.K r‖ ≤ K) (hκ : ∀ i j, ‖κ i j‖ ≤ Cκ/n^(q.1+q.2+1))
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hY : Real.sqrt (physicalBlockEnergy
      (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B)) ≤ CY*n/η*Real.sqrt Z) :
    ‖∑ i, ∑ j, κ i j*P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j‖ ≤
      (4*Cκ*coefficientCutConstant M K ‖φ‖ q*CY)*Real.sqrt Z/(n^2*η*Real.sqrt η) := by
  let Y := P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B
  let C := coefficientCutConstant M K ‖φ‖ q
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hC : 0 ≤ C := coefficientCutConstant_nonneg M K ‖φ‖ q hM hK (norm_nonneg _)
  have hE : 0 ≤ physicalBlockEnergy Y := by
    unfold physicalBlockEnergy
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; nlinarith
  have hEnergy : physicalBlockEnergy Y ≤ (CY*n/η*Real.sqrt Z)^2 := by
    rw [← Real.sq_sqrt hE]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hY 2
  have hf := P.offDiagonalCoefficientDerivative_square_sum p hP zs zt hs ht r b B φ q z M K hM hK hKr hG
  have hΦ : (∑ ij : Fin N × Fin N,
      ‖P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z ij.1 ij.2‖^2) ≤
      ((4*C*CY)*Real.sqrt Z/η)^2 := by
    rw [Fintype.sum_prod_type]
    apply hf.trans
    calc
      _ ≤ ((N : ℝ)⁻¹*C)^2*(16*(N : ℝ)*(CY*n/η*Real.sqrt Z)^2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have ht : 8*((N : ℝ)+1) ≤ 16*(N : ℝ) := by linarith
        exact mul_le_mul ht hEnergy hE (by positivity)
      _ = _ := by
        rw [hN]
        field_simp [ne_of_gt hnpos,ne_of_gt hη]
        <;> ring
  have hh := higher_order_no_factor_cut_bound
    (fun ij : Fin N × Fin N => κ ij.1 ij.2)
    (fun ij : Fin N × Fin N =>
      P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z ij.1 ij.2)
    n η Z Cκ (4*C*CY) hn hη hηone hCκ (by positivity) (q.1+q.2) hq
    (by simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,hN]; ring_nf; rfl)
    (fun ij => hκ ij.1 ij.2) hΦ
  simpa only [Fintype.sum_prod_type,show Cκ*(4*C*CY)=4*Cκ*C*CY by ring] using hh


/-- Exact assembly of the full independent-entry sum into the two physical
cut geometries, before applying any norm bound. -/
theorem entryCoefficientDerivative_sum_split
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (κ : EntryIndex k N × Bool → ℂ) :
    (∑ v, κ v*P.entryCoefficientDerivative p hP zs zt hs ht B φ q z v) =
      ∑ r, ∑ b : Bool,
        ((∑ i, ∑ j, upperCoordinateWeight κ r b i j *
          P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j) +
        ∑ i, κ ((r,⟨(i,i),le_rfl⟩),b)*
          P.diagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i) := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [sum_upper_triangular_dependent]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i<j
  · simp [offDiagonalCoefficientDerivative,upperCoordinateWeight,hij,hij.le,entryCoefficientDerivative]
  · simp [offDiagonalCoefficientDerivative,hij]

/-- Both off-diagonal no-factor cases in a single order-uniform statement. -/
theorem offDiagonalCoefficientDerivative_no_factor_scale
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ) (hq : 2 ≤ q.1+q.2)
    (z : EntryIndex k N → ℂ) (κ : Matrix (Fin N) (Fin N) ℂ) (Cκ M K CG CY n η Z : ℝ)
    (hCκ : 0 ≤ Cκ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCG : 0 ≤ CG) (hCY : 0 ≤ CY)
    (hn : 1 ≤ n) (hN : (N : ℝ)=n^2) (hη : 0 < η) (hηone : η ≤ 1)
    (hKr : ‖P.K r‖ ≤ K) (hκ : ∀ i j, ‖κ i j‖ ≤ Cκ/n^(q.1+q.2+1))
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hGo : ∀ (s : Bool) i j, i ≠ j → ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ CG/(n*Real.sqrt η))
    (hY : Real.sqrt (physicalBlockEnergy
      (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B)) ≤ CY*n/η*Real.sqrt Z) :
    ‖∑ i, ∑ j, κ i j*P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j‖ ≤
      Cκ*(96*‖φ‖*K^3*CY*(M^2+M*CG)+4*coefficientCutConstant M K ‖φ‖ q*CY)*
        Real.sqrt Z/(n^2*η*Real.sqrt η) := by
  have hC := coefficientCutConstant_nonneg M K ‖φ‖ q hM hK (norm_nonneg _)
  by_cases hq2 : q.1+q.2=2
  · have hh := P.offDiagonalCoefficientDerivative_third_cumulant_scale p hP zs zt hs ht r b B φ
      q hq2 z κ Cκ K M CG CY n η Z hCκ hK hM hCG hCY (zero_lt_one.trans_le hn) hN hη hηone
      hKr (by simpa only [hq2] using hκ) hG hGo hY
    apply hh.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    nlinarith [mul_nonneg hCκ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hC) hCY)]
  · have hh := P.offDiagonalCoefficientDerivative_higher_no_factor_scale p hP zs zt hs ht r b B φ
      q (by omega) z κ Cκ M K CY n η Z hCκ hM hK hCY hn hN hη hηone hKr hκ hG hY
    apply hh.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hz : 0 ≤ Cκ*(96*‖φ‖*K^3*CY*(M^2+M*CG)) := by positivity
    nlinarith


/-- Every dependence on fixed coefficients, cut order and the finite number
of inputs is explicit and independent of physical matrix size. -/
def coefficientOnlyCutConstant (k : ℕ) (M K P₀ CG CY : ℝ) (q : ℕ × ℕ) : ℝ :=
  2*(k : ℝ)*(96*P₀*K^3*CY*(M^2+M*CG)+8*coefficientCutConstant M K P₀ q*CY)

theorem coefficientOnlyCutConstant_nonneg (k : ℕ) (M K P₀ CG CY : ℝ) (q : ℕ × ℕ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P₀) (hCG : 0 ≤ CG) (hCY : 0 ≤ CY) :
    0 ≤ coefficientOnlyCutConstant k M K P₀ CG CY q := by
  have hh := coefficientCutConstant_nonneg M K P₀ q hM hK hP
  unfold coefficientOnlyCutConstant
  positivity

/-- The complete coefficient-only cumulant channel over actual independent
entries and both coordinate directions. All derivative cuts have been proved. -/
theorem entryCoefficientDerivative_no_factor_bound
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ) (hq : 2 ≤ q.1+q.2)
    (z : EntryIndex k N → ℂ) (κ : EntryIndex k N × Bool → ℂ) (Cκ M K CG CY n η Z : ℝ)
    (hCκ : 0 ≤ Cκ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCG : 0 ≤ CG) (hCY : 0 ≤ CY)
    (hn : 1 ≤ n) (hN : (N : ℝ)=n^2) (hη : 0 < η) (hηone : η ≤ 1)
    (hKr : ∀ r, ‖P.K r‖ ≤ K) (hκ : ∀ v, ‖κ v‖ ≤ Cκ/n^(q.1+q.2+1))
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hGo : ∀ (s : Bool) i j, i ≠ j → ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ CG/(n*Real.sqrt η))
    (hY : Real.sqrt (physicalBlockEnergy
      (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B)) ≤ CY*n/η*Real.sqrt Z) :
    ‖∑ v, κ v*P.entryCoefficientDerivative p hP zs zt hs ht B φ q z v‖ ≤
      Cκ*coefficientOnlyCutConstant k M K ‖φ‖ CG CY q*Real.sqrt Z/(n^2*η*Real.sqrt η) := by
  let D := 96*‖φ‖*K^3*CY*(M^2+M*CG)+8*coefficientCutConstant M K ‖φ‖ q*CY
  have hκoff (r : Fin k) (b : Bool) (i j : Fin N) :
      ‖upperCoordinateWeight κ r b i j‖ ≤ Cκ/n^(q.1+q.2+1) := by
    unfold upperCoordinateWeight
    split_ifs
    · exact hκ _
    · simpa only [norm_zero] using (show 0 ≤ Cκ/n^(q.1+q.2+1) by positivity)
  rw [P.entryCoefficientDerivative_sum_split]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r, ∑ b : Bool,
      ‖(∑ i, ∑ j, upperCoordinateWeight κ r b i j *
          P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j) +
        ∑ i, κ ((r,⟨(i,i),le_rfl⟩),b)*
          P.diagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i‖ :=
      Finset.sum_le_sum (fun r _ => norm_sum_le _ _)
    _ ≤ ∑ _r : Fin k, ∑ _b : Bool, Cκ*D*Real.sqrt Z/(n^2*η*Real.sqrt η) := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro b _
      have ho := P.offDiagonalCoefficientDerivative_no_factor_scale p hP zs zt hs ht r b B φ q hq z
        (upperCoordinateWeight κ r b) Cκ M K CG CY n η Z hCκ hM hK hCG hCY hn hN hη hηone
        (hKr r) (hκoff r b) hG hGo hY
      have hd := P.diagonalCoefficientDerivative_no_factor_scale p hP zs zt hs ht r b B φ q hq z
        (fun i => κ ((r,⟨(i,i),le_rfl⟩),b)) Cκ M K CY n η Z hCκ hM hK hCY hn hN hη hηone
        (hKr r) (fun i => hκ _) hG hY
      exact (norm_add_le _ _).trans ((add_le_add ho hd).trans_eq (by dsimp [D]; ring))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      dsimp [D,coefficientOnlyCutConstant]
      ring

/-- The common-constant form used by the full Leibniz allocation theorem. -/
theorem entryCoefficientDerivative_no_factor_common_constant
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ) (hq : 2 ≤ q.1+q.2)
    (z : EntryIndex k N → ℂ) (κ : EntryIndex k N × Bool → ℂ) (C M K CG CY n η Z : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCG : 0 ≤ CG) (hCY : 0 ≤ CY)
    (hn : 1 ≤ n) (hN : (N : ℝ)=n^2) (hη : 0 < η) (hηone : η ≤ 1)
    (hKr : ∀ r, ‖P.K r‖ ≤ K) (hκ : ∀ v, ‖κ v‖ ≤ C/n^(q.1+q.2+1))
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hGo : ∀ (s : Bool) i j, i ≠ j → ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ CG/(n*Real.sqrt η))
    (hY : Real.sqrt (physicalBlockEnergy
      (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B)) ≤ CY*n/η*Real.sqrt Z)
    (hCut : coefficientOnlyCutConstant k M K ‖φ‖ CG CY q ≤ C) :
    ‖∑ v, κ v*P.entryCoefficientDerivative p hP zs zt hs ht B φ q z v‖ ≤
      C^2*Real.sqrt Z/(n^2*η*Real.sqrt η) := by
  apply (P.entryCoefficientDerivative_no_factor_bound p hP zs zt hs ht B φ q hq z κ
    C M K CG CY n η Z hC hM hK hCG hCY hn hN hη hηone hKr hκ hG hGo hY).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [pow_two] using mul_le_mul_of_nonneg_left hCut hC

end Pencil
end PolynomialWigner
