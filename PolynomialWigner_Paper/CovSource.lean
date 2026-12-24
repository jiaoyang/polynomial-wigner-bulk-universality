import PolynomialWigner_Paper.Energy
import PolynomialWigner.ActualProjectedErrorBounds

/-! Re-specialize the pair estimate of ActualProjectedErrorBounds at
the Euclidean operator norm. This also permits an improved bound for
regular chains in the expectation argument. -/
noncomputable section
open MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (W : WignerInput k β Ω μ)
set_option maxHeartbeats 1000000

theorem covariancePair {d N : ℕ} (P : Pencil k d)
    (A B : Matrix (Fin N) (Fin N) (InternalMatrix d)) (V : ℝ) (hV : 0 ≤ V)
    (hv : ∀ r i, W.diagonalVarianceProfile N r i ≤ V) :
    ‖physicalBlockMean (N : ℂ)⁻¹ (W.actualCovarianceError P N A*B)‖ ≤
      ((N : ℝ)⁻¹^2*(V+3)*(∑ r, ‖P.K r‖^2))*
        (Real.sqrt (physicalBlockEnergy A)*Real.sqrt (physicalBlockEnergy B)) := by
  let a := (N : ℂ)⁻¹
  let E := fun r => if β = .one then
    realCovarianceError a (P.K r) (fun i => (W.diagonalVarianceProfile N r i : ℂ)) A
    else complexCovarianceError a (P.K r) (fun i => (W.diagonalVarianceProfile N r i : ℂ)) A
  have hp (r : Fin k) (i : Fin N) : ‖(W.diagonalVarianceProfile N r i : ℂ)‖ ≤ V := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (W.diagonalVarianceProfile_nonneg N r i)]
    exact hv r i
  have hb (r : Fin k) : ‖physicalBlockMean a (E r*B)‖ ≤
      (‖a‖^2*(V+3)*‖P.K r‖^2)*
        (Real.sqrt (physicalBlockEnergy A)*Real.sqrt (physicalBlockEnergy B)) := by
    dsimp [E]
    split_ifs
    · have hh := norm_realCovarianceError_pair_le a (P.K r)
        (fun i => (W.diagonalVarianceProfile N r i : ℂ)) A B (V+2) (by positivity)
        (fun i => (norm_sub_le _ _).trans (by simpa using add_le_add_right (hp r i) 2))
      simpa only [show (1 : ℝ)+(V+2)=V+3 by ring] using hh
    · apply (norm_complexCovarianceError_pair_le a (P.K r)
        (fun i => (W.diagonalVarianceProfile N r i : ℂ)) A B (V+1) (by positivity)
        (fun i => (norm_sub_le _ _).trans (by simpa using add_le_add_right (hp r i) 1))).trans
      gcongr
      linarith
  have he : W.actualCovarianceError P N A = ∑ r, E r := by
    unfold WignerInput.actualCovarianceError E
    split_ifs <;> rfl
  rw [he,Finset.sum_mul]
  have hm : physicalBlockMean a (∑ r, E r*B) = ∑ r, physicalBlockMean a (E r*B) := by
    simp only [physicalBlockMean,Matrix.trace_sum,Finset.smul_sum]
  change ‖physicalBlockMean a (∑ r, E r*B)‖ ≤ _
  rw [hm]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun r _ => hb r)).trans_eq
  simp only [Finset.sum_mul,Finset.mul_sum,a,norm_inv,Complex.norm_natCast]

def project (B : InternalMatrix d) : Blocks d N →ₗ[ℂ] ℂ where
  toFun X := ntr (X * physicalLift B)
  map_add' X Y := by simp only [Matrix.add_mul,ntr,physicalBlockMean_add,trace_add]
  map_smul' t X := by simp [ntr,Matrix.smul_mul]

theorem projectMean (B : InternalMatrix d) (X : Blocks d N) :
    project B X = trace (mean X * B) := by
  change ntr (X * physicalLift B) = _
  rw [ntr,physicalBlockMean_mul_physicalLift]

def correction (P : Pencil k d) (A B : InternalMatrix d) (L : PairMatrix d N) : ℂ :=
  let R := invs L
  let Y := pairBlock R A
  project B (W.actualCovarianceError P N (singleBlock R false) * Y +
    W.actualCovarianceError P N Y * singleBlock R true)

def correctionCost (P : Pencil k d) (C M V : ℝ) :=
  dimC d * M * ((V+3)*varianceCost P) * 2 * chainConstant d C

theorem correctionHS (P : Pencil k d) (A B : InternalMatrix d) (L : PairMatrix d N)
    {C η M V : ℝ} (h : ∀ i, Point (invs L i) η C) (hb : ‖B‖ ≤ M)
    (hv : 0 ≤ V) (hv' : ∀ r i, W.diagonalVarianceProfile N r i ≤ V) :
    ‖correction W P A B L‖ ≤ correctionCost P C M V * (N:ℝ)⁻¹^2 *
      Real.sqrt ((N:ℝ)/η) * bHS (pairBlock (invs L) A) := by
  let R := invs L
  let Y := pairBlock R A
  have hg (i) : bHS (singleBlock R i) ≤ chainConstant d C * Real.sqrt ((N:ℝ)/η) := by
    simpa only [mul_one] using (Leg.pure (Chain.single (h i))).energy
  have hd := dimC_pos (d:=d)
  have hk := chainConstant_pos (d:=d) (h false).const
  have hm := (norm_nonneg _).trans hb
  have hy : 0 ≤ bHS Y := Real.sqrt_nonneg _
  have hw : 0 ≤ varianceCost P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let Z := (N:ℝ)⁻¹^2*(V+3)*varianceCost P
  have hz : 0 ≤ Z := by unfold Z; positivity
  have h1 := (covariancePair W P (singleBlock R false) Y V hv hv').trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg false) hy) hz)
  have h2 := (covariancePair W P Y (singleBlock R true) V hv hv').trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg true) hy) hz)
  unfold correction
  dsimp only
  rw [projectMean,mean,physicalBlockMean_add]
  apply (normTraceOp _).trans
  apply (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul ((norm_add_le _ _).trans (add_le_add h1 h2)) hb (norm_nonneg _)
      (by positivity))) hd.le).trans_eq
  unfold correctionCost varianceCost Y R bHS
  ring

theorem correctionEstimate (P : Pencil k d) (A B : InternalMatrix d) (L : PairMatrix d N)
    {C η M V : ℝ} (h : ∀ i, Point (invs L i) η C) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M)
    (hv : 0 ≤ V) (hv' : ∀ r i, W.diagonalVarianceProfile N r i ≤ V) :
    ‖correction W P A B L‖ ≤ correctionCost P C M V * chainConstant d C * psi N η := by
  have he := (h false).pos
  have hx := (Leg.pure (Chain.pair (h false) (h true) A)).energy
  simp only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply] at hx
  have hd := dimC_pos (d:=d)
  have hk := chainConstant_pos (d:=d) (h false).const
  have hm := (norm_nonneg _).trans hb
  have hw : 0 ≤ varianceCost P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ correctionCost P C M V := by unfold correctionCost; positivity
  apply (correctionHS W P A B L h hb hv hv').trans
  apply (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ha he.le) (by positivity))) (by positivity)).trans_eq
  unfold psi
  by_cases hn : N=0
  · simp [hn]
  have hs := Real.sq_sqrt (show 0 ≤ (N:ℝ)/η by positivity)
  calc
    _ = correctionCost P C M V * chainConstant d C * (N:ℝ)⁻¹^2 *
        Real.sqrt ((N:ℝ)/η)^2 / η := by ring
    _ = _ := by rw [hs]; field_simp; ring

#print axioms correctionEstimate
end PolynomialWigner.Paper45
