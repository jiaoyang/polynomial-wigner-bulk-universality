import PolynomialWigner.HighMomentFirstDerivative
import PolynomialWigner.ActualMomentEnergy
import PolynomialWigner.ActualFullTraceCuts

/-! The actual second-cumulant derivative channel, with both initial square gains. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem highMomentTest_first_ofFn {n : ℕ} (J : Fin n → BivariateSmoothJet)
    (m : ℕ) (i : Fin n) (b : Bool) (x y : ℝ) :
    (SmoothTestExpression.highMomentTest (J i) (List.ofFn J) m).smoothJet.value
      (if b then (0,1) else (1,0)) x y =
      highMomentFirstValue (fun j => (J j).value (0,0) x y)
        (fun j => (J j).value (if b then (0,1) else (1,0)) x y) m i := by
  rw [SmoothTestExpression.highMomentTest_first]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,highMomentFirstValue,regularTraceSize,
    Real.sq_sqrt (show 0 ≤ 1+∑ j, ‖(J j).value (0,0) x y‖^2 by positivity)]

/-- The genuine first trace derivative, on the original entry tuple. -/
def actualTraceFirstDerivative {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (v : EntryIndex k N × Bool)
    (z : EntryIndex k N → ℂ) : ℂ :=
  (T.jet P p hP v.1 (fun j => z j)).value (if v.2 then (0,1) else (1,0)) (z v.1).re (z v.1).im

theorem actualHighMomentDerivative_eq_firstValue {k d N n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d)
    (m : ℕ) (i : Fin n) (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) :
    actualHighMomentDerivative P p hP (T i) (List.ofFn T) m v z =
      highMomentFirstValue (fun j => (T j).matrixValue P (hermitianMatricesFromEntries z))
        (fun j => actualTraceFirstDerivative P p hP (T j) v z) m i := by
  unfold actualHighMomentDerivative entryJetObservable actualHighMomentJet
  simp only [List.map_ofFn,Function.comp_def]
  rw [highMomentTest_first_ofFn (fun j => (T j).jet P p hP v.1 (fun a => z a)) m i v.2]
  have he : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  simp only [Function.comp_def,TwoResolventTraceData.jet_value,he,actualTraceFirstDerivative]

/-- The exact cyclic cut formula for this first derivative, at the original tuple. -/
theorem actualTraceFirstDerivative_eq_cut {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) :
    actualTraceFirstDerivative P p hP T v z = (N : ℂ)⁻¹ * internalTraceFunctional d
      (Matrix.trace (physicalEntryDirection P.K v.1 v.2 *
        T.firstTraceCut P (hermitianMatricesFromEntries z))) := by
  unfold actualTraceFirstDerivative
  rw [T.jet_first_trace_cut]
  have he : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1 => z j) = z :=
    replaceEntry_original (fun j z => z j) v.1 z
  rw [he]

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- A uniform actual covariance constant, with the physical `N⁻¹` scale. -/
theorem entryCoordinateVariance_bound (N : ℕ) (hN : 0 < N) (v : EntryIndex k N × Bool) :
    ‖W.entryCoordinateVariance N v‖ ≤
      (W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*(N : ℝ)⁻¹ := by
  have hs : (Real.sqrt (N : ℝ))⁻¹^2 = (N : ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  have h₀ := W.entryCumulantBudget_nonneg (1,0)
  have h₁ := W.entryCumulantBudget_nonneg (0,1)
  unfold entryCoordinateVariance
  cases hb : v.2
  · simp only [Bool.false_eq_true,if_false]
    have hh := W.entryCumulantCoefficient_bound N hN v.1 false (1,0)
    simp only [Prod.fst,Prod.snd,add_zero,hs] at hh
    apply hh.trans
    nlinarith [mul_nonneg h₀ (show 0 ≤ (N : ℝ)⁻¹ by positivity),
      mul_nonneg h₁ (show 0 ≤ (N : ℝ)⁻¹ by positivity)]
  · simp only [if_true]
    have hh := W.entryCumulantCoefficient_bound N hN v.1 true (0,1)
    simp only [Prod.fst,Prod.snd,zero_add,hs] at hh
    apply hh.trans
    nlinarith [mul_nonneg h₀ (show 0 ≤ (N : ℝ)⁻¹ by positivity),
      mul_nonneg h₁ (show 0 ≤ (N : ℝ)⁻¹ by positivity)]

/-- The actual second-cumulant test-derivative observable before expectation. -/
def actualSecondCumulantTuple {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ) : ℂ :=
  ∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
    actualCoefficientDerivative P p hP T φ (0,0) z v *
    actualHighMomentDerivative P p hP T l m v z

/-- Exact derivative allocation and the two initial square sums give the
actual second-cumulant channel bound, before the regular HS estimates. -/
theorem actualSecondCumulantTuple_bound {d N n : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d) (m : ℕ) (i : Fin n)
    (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ) (hN : 0 < N)
    (A : ℝ) (B : Fin n → ℝ) (hA : 0 ≤ A) (hB : ∀ j, 0 ≤ B j)
    (hΦ : (∑ v, ‖actualCoefficientDerivative P p hP (T i) φ (0,0) z v‖^2) ≤ A^2)
    (hg : ∀ j, (∑ v, ‖actualTraceFirstDerivative P p hP (T j) v z‖^2) ≤ (B j)^2) :
    ‖W.actualSecondCumulantTuple P p hP (T i) (List.ofFn T) m φ z‖ ≤
      ((W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*(N : ℝ)⁻¹)*
        A*(B i+2*m*∑ j, B j)*
        regularTraceSize (fun j => (T j).matrixValue P (hermitianMatricesFromEntries z))^(2*m) := by
  unfold actualSecondCumulantTuple
  simp_rw [actualHighMomentDerivative_eq_firstValue]
  apply weighted_highMomentFirstValue_sum _ _ _ _ m i _ A B _ hA hB
    (W.entryCoordinateVariance_bound N hN) hΦ hg
  exact mul_nonneg (add_nonneg (W.entryCumulantBudget_nonneg _) (W.entryCumulantBudget_nonneg _))
    (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Both square-sum improvements are now proved from the actual coefficient
and cyclic trace cuts. Only the undifferentiated pair/triple HS energies remain. -/
theorem actualSecondCumulantTuple_energy_bound {d N n : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d) (m : ℕ) (i : Fin n)
    (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ) (hN : 0 < N)
    (K AY AT : ℝ) (hK : 0 ≤ K) (hAY : 0 ≤ AY) (hAT : 0 ≤ AT)
    (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hY : physicalBlockEnergy (P.physicalTwoResolvent (T i).zs (T i).zt
      (hermitianMatricesFromEntries z) (T i).Ba) ≤ AY^2)
    (hT : ∀ j, physicalBlockEnergy ((T j).firstTraceCut P (hermitianMatricesFromEntries z)) ≤ AT^2) :
    ‖W.actualSecondCumulantTuple P p hP (T i) (List.ofFn T) m φ z‖ ≤
      (8*(k : ℝ)*(W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*
        ‖φ‖*‖internalTraceFunctional d‖*K^2*(1+2*m*n))*
        (N : ℝ)⁻¹^3*AY*AT*
        regularTraceSize (fun j => (T j).matrixValue P (hermitianMatricesFromEntries z))^(2*m) := by
  let A := Real.sqrt (8*(k : ℝ))*((N : ℝ)⁻¹*(‖φ‖*K))*AY
  let B := Real.sqrt (8*(k : ℝ))*((N : ℝ)⁻¹*(‖internalTraceFunctional d‖*K))*AT
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp : (∑ v, ‖actualCoefficientDerivative P p hP (T i) φ (0,0) z v‖^2) ≤ A^2 := by
    apply (actualCoefficientDerivative_zero_square_sum P p hP (T i) φ z K hKs).trans
    apply (mul_le_mul_of_nonneg_left hY (by positivity)).trans_eq
    dsimp [A]
    simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 8*(k : ℝ))]
  have ht (j) : (∑ v, ‖actualTraceFirstDerivative P p hP (T j) v z‖^2) ≤ B^2 := by
    have hh := actualTraceDerivative_matching_first_square_sum P p hP (T j) z K hKs
    change (∑ v, ‖actualTraceFirstDerivative P p hP (T j) v z‖^2) ≤ _ at hh
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left (hT j) (by positivity)).trans_eq
    dsimp [B]
    simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 8*(k : ℝ))]
  apply (W.actualSecondCumulantTuple_bound P p hP T m i φ z hN A (fun _ => B)
    hA (fun _ => hB) hp ht).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,A,B]
  ring_nf
  simp only [Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ)*8)]
  ring

/-- Inserting the actual regular pair/triple energy scales proves (3.57)
with the high-moment weights already differentiated. -/
theorem actualSecondCumulantTuple_scale {d N n : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d) (m : ℕ) (i : Fin n)
    (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ) (hN : 0 < N)
    (K CY CT η : ℝ) (hK : 0 ≤ K) (hCY : 0 ≤ CY) (hCT : 0 ≤ CT) (hη : 0 < η)
    (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hY : Real.sqrt (physicalBlockEnergy (P.physicalTwoResolvent (T i).zs (T i).zt
      (hermitianMatricesFromEntries z) (T i).Ba)) ≤
        CY*Real.sqrt N/η*Real.sqrt (regularTraceSize (fun j => (T j).matrixValue P (hermitianMatricesFromEntries z))))
    (hT : ∀ j, Real.sqrt (physicalBlockEnergy ((T j).firstTraceCut P (hermitianMatricesFromEntries z))) ≤
        CT*Real.sqrt N/η^2*Real.sqrt (regularTraceSize (fun j => (T j).matrixValue P (hermitianMatricesFromEntries z)))) :
    ‖W.actualSecondCumulantTuple P p hP (T i) (List.ofFn T) m φ z‖ ≤
      (8*(k : ℝ)*(W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*
        ‖φ‖*‖internalTraceFunctional d‖*K^2*(1+2*m*n)*CY*CT)*
        regularTraceSize (fun j => (T j).matrixValue P (hermitianMatricesFromEntries z))^(2*m+1)/
          ((N : ℝ)^2*η^3) := by
  let Z := regularTraceSize (fun j => (T j).matrixValue P (hermitianMatricesFromEntries z))
  have hZ : 0 ≤ Z := zero_le_one.trans (one_le_regularTraceSize _)
  have hNs : 0 < (N : ℝ) := by exact_mod_cast hN
  have henergy (Y : Matrix (Fin N) (Fin N) (InternalMatrix d)) : 0 ≤ physicalBlockEnergy Y :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  apply (W.actualSecondCumulantTuple_energy_bound P p hP T m i φ z hN K
    (CY*Real.sqrt N/η*Real.sqrt Z) (CT*Real.sqrt N/η^2*Real.sqrt Z)
    hK (by positivity) (by positivity) hKs
    (by rw [←Real.sq_sqrt (henergy _)]; exact pow_le_pow_left₀ (by positivity) hY 2)
    (fun j => by rw [←Real.sq_sqrt (henergy _)]; exact pow_le_pow_left₀ (by positivity) (hT j) 2)).trans_eq
  change _ = _*Z^(2*m+1)/_
  field_simp
  ring_nf
  rw [Real.sq_sqrt hNs.le,Real.sq_sqrt hZ]
  ring

end WignerInput
end PolynomialWigner
