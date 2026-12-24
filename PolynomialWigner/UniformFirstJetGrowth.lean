import PolynomialWigner.ActualSecondCumulantChannel

/-! Dimension-uniform polynomial growth of genuine trace and coefficient atoms. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A rough single-resolvent entry bound controls each genuine jet atom with
an exponent independent of physical dimension. -/
theorem original_word_jet_uniform_bound {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (a : EntryIndex k N) (z : EntryIndex k N → ℂ)
    (ψ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ)
    (C K CB P₀ : ℝ) (r : ℕ) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : (∑ i, ∑ j, ‖T.Ba i j‖) ≤ CB)
    (hψ : ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) → ‖ψ U‖ ≤ P₀*A)
    (hrough : ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then T.zt else T.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r) (q : ℕ × ℕ) :
    ‖(P.hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht a (fun j => z j)
      (physicalBlocks.symm (physicalLift T.Ba)) ψ).value q (z a).re (z a).im‖ ≤
      (actualWordRoughConstant (d := d) K CB P₀ q*(max 1 C)^actualWordRoughDegree q)*
        ((N : ℝ)*entryNormEnvelope z)^(r*actualWordRoughDegree q+1) := by
  let R := (N : ℝ)*entryNormEnvelope z
  let M := max 1 C*R^r
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hn (entryNormEnvelope_one_le z)
  have hNR : (N : ℝ) ≤ R := le_mul_of_one_le_right (Nat.cast_nonneg N) (entryNormEnvelope_one_le z)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hR)
  have he : replaceEntry a (⟨(z a).re,(z a).im⟩ : ℂ) (fun j : OtherEntry a => z j) = z :=
    replaceEntry_original (fun j z => z j) a z
  have hb := P.hermitian_word_jet_bound p hP T.zs T.zt T.hs T.ht a (fun j => z j) T.Ba ψ
    M K P₀ (zero_le_one.trans hM) hK hP₀ hN hψ hKentries q (z a).re (z a).im (by
      rw [he]
      intro b i j
      exact (hrough b i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hc := (actualWordJetConstant_mono (d := d) M K _ CB P₀ P₀ q (zero_le_one.trans hM) hK hP₀ hB le_rfl).trans
    (actualWordJetConstant_le_rough (d := d) M K CB P₀ q hM hK hCB hP₀)
  apply hb.trans
  apply (mul_le_mul hc hNR (Nat.cast_nonneg N) (mul_nonneg
    (actualWordRoughConstant_nonneg (d := d) K CB P₀ q hK hCB hP₀) (pow_nonneg (zero_le_one.trans hM) _))).trans_eq
  dsimp [M,R]
  rw [mul_pow,←pow_mul,pow_succ]
  ring

/-- The actual scalar trace derivatives inherit this uniform atom bound. -/
theorem actualTraceDerivative_uniform_bound {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ)
    (C K CB P₀ : ℝ) (r : ℕ) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : (∑ i, ∑ j, ‖T.Ba i j‖) ≤ CB)
    (hD : (∑ i, ∑ j, ‖T.Bb i j‖) ≤ P₀)
    (hrough : ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then T.zt else T.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r) (q : ℕ × ℕ) :
    ‖actualTraceDerivative P p hP T q z v‖ ≤
      (actualWordRoughConstant (d := d) K CB P₀ q*(max 1 C)^actualWordRoughDegree q)*
        ((N : ℝ)*entryNormEnvelope z)^(r*actualWordRoughDegree q+1) := by
  exact original_word_jet_uniform_bound P p hP T v.1 z
    (projectedPhysicalTrace (N : ℂ)⁻¹ T.Bb) C K CB P₀ r hK hCB hP₀ hN hKentries hB
    (fun U A hA hU => (projectedPhysicalTrace_entry_bound N hN T.Bb U A hA hU).trans
      (mul_le_mul_of_nonneg_right hD hA)) hrough q

/-- The coefficient atom obeys the same uniform rough degree; the only
functional input is its deterministic bounded finite-support contraction. -/
theorem actualCoefficientDerivative_uniform_bound {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (φ : InternalMatrix d →L[ℂ] ℂ) (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ)
    (C K CB P₀ : ℝ) (r : ℕ) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : (∑ i, ∑ j, ‖T.Ba i j‖) ≤ CB)
    (hφ : ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional (normalizedPhysicalTraceFunctional N φ)
        (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then T.zt else T.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r) (q : ℕ × ℕ) :
    ‖actualCoefficientDerivative P p hP T φ q z v‖ ≤
      (actualWordRoughConstant (d := d) K CB P₀ q*(max 1 C)^actualWordRoughDegree q)*
        ((N : ℝ)*entryNormEnvelope z)^(r*actualWordRoughDegree q+1) :=
  original_word_jet_uniform_bound P p hP T v.1 z _ C K CB P₀ r hK hCB hP₀ hN hKentries hB hφ hrough q


/-- A finite collection of atom orders admits one common constant and degree. -/
theorem finite_atom_growth_bound (Q : Finset (ℕ × ℕ)) (A : (ℕ × ℕ) → ℝ)
    (s : (ℕ × ℕ) → ℕ) (hA : ∀ q, 0 ≤ A q) (R : ℝ) (hR : 1 ≤ R)
    (q : ℕ × ℕ) (hq : q ∈ Q) :
    A q*R^(s q) ≤ (∑ p ∈ Q, A p)*R^(∑ p ∈ Q, s p) := by
  apply mul_le_mul (Finset.single_le_sum (fun p _ => hA p) hq)
    (pow_le_pow_right₀ hR (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq))
    (pow_nonneg (zero_le_one.trans hR) _) (Finset.sum_nonneg (fun p _ => hA p))

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- Uniform polynomial bounds on the genuine first atoms control the whole
second-cumulant channel, including the exact quadratic number of entries. -/
theorem actualSecondCumulantTuple_polynomial_bound {d N n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d)
    (m : ℕ) (i : Fin n) (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ)
    (hN : 0 < N) (A : ℝ) (s : ℕ) (hA : 0 ≤ A)
    (hΦ : ∀ v, ‖actualCoefficientDerivative P p hP (T i) φ (0,0) z v‖ ≤
      A*((N : ℝ)*entryNormEnvelope z)^s)
    (ht : ∀ (_v : EntryIndex k N × Bool) j, ‖(T j).matrixValue P (hermitianMatricesFromEntries z)‖ ≤
      A*((N : ℝ)*entryNormEnvelope z)^s)
    (hg : ∀ v j, ‖actualTraceFirstDerivative P p hP (T j) v z‖ ≤
      A*((N : ℝ)*entryNormEnvelope z)^s) :
    ‖W.actualSecondCumulantTuple P p hP (T i) (List.ofFn T) m φ z‖ ≤
      (2*(k : ℝ)*(W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*
        A*(1+n*A)^(2*m)*(A+2*m*n*A))*
        ((N : ℝ)*entryNormEnvelope z)^((2*m+2)*s+2) := by
  let R := (N : ℝ)*entryNormEnvelope z
  let Z := regularTraceSize (fun j => (T j).matrixValue P (hermitianMatricesFromEntries z))
  let Cκ := W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1)
  let B := Cκ*A*(1+n*A)^(2*m)*(A+2*m*n*A)
  have hκ : 0 ≤ Cκ := add_nonneg (W.entryCumulantBudget_nonneg _) (W.entryCumulantBudget_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hn (entryNormEnvelope_one_le z)
  have hNR : (N : ℝ) ≤ R := le_mul_of_one_le_right (Nat.cast_nonneg N) (entryNormEnvelope_one_le z)
  have hv (v : EntryIndex k N × Bool) :
      ‖W.entryCoordinateVariance N v*actualCoefficientDerivative P p hP (T i) φ (0,0) z v*
        actualHighMomentDerivative P p hP (T i) (List.ofFn T) m v z‖ ≤ B*R^((2*m+2)*s) := by
    have hZ : Z ≤ (1+n*A)*R^s := by
      apply (regularTraceSize_le_envelope _).trans
      change 1+∑ j, ‖(T j).matrixValue P (hermitianMatricesFromEntries z)‖ ≤ _
      have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ht v j)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      have hp := one_le_pow₀ hR (n := s)
      nlinarith
    have hgs : (∑ j, ‖actualTraceFirstDerivative P p hP (T j) v z‖) ≤ n*(A*R^s) := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hg v j)
    have hcv : ‖W.entryCoordinateVariance N v‖ ≤ Cκ :=
      (W.entryCoordinateVariance_bound N hN v).trans
        (mul_le_of_le_one_right hκ (inv_le_one_of_one_le₀ hn))
    have hgrad : ‖actualHighMomentDerivative P p hP (T i) (List.ofFn T) m v z‖ ≤
        ((1+n*A)*R^s)^(2*m)*((A+2*m*n*A)*R^s) := by
      rw [actualHighMomentDerivative_eq_firstValue]
      apply (highMomentFirstValue_norm _ _ m i).trans
      apply mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (one_le_regularTraceSize _)) hZ _)
        ((add_le_add (hg v i) (mul_le_mul_of_nonneg_left hgs (by positivity))).trans_eq (by ring))
        (by positivity) (by positivity)
    simp only [norm_mul]
    apply (mul_le_mul (mul_le_mul hcv (hΦ v) (norm_nonneg _) hκ) hgrad
      (norm_nonneg _) (mul_nonneg hκ (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _)))).trans_eq
    change Cκ*(A*R^s)*(((1+n*A)*R^s)^(2*m)*((A+2*m*n*A)*R^s)) =
      (Cκ*A*(1+n*A)^(2*m)*(A+2*m*n*A))*R^((2*m+2)*s)
    simp only [mul_pow,←pow_mul]
    have he : (2*m+2)*s = s+s*(2*m)+s := by ring
    rw [he,pow_add,pow_add]
    ring
  unfold actualSecondCumulantTuple
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ (Fintype.card (EntryIndex k N × Bool) : ℝ)*(B*R^((2*m+2)*s)) := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hv v)
    _ ≤ ((2*k*N^2 : ℕ) : ℝ)*(B*R^((2*m+2)*s)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_entryCoordinates_le k N) (by positivity)
    _ = 2*(k : ℝ)*B*(N : ℝ)^2*R^((2*m+2)*s) := by push_cast; ring
    _ ≤ 2*(k : ℝ)*B*R^2*R^((2*m+2)*s) := by gcongr
    _ = _ := by dsimp [B,Cκ,R]; rw [pow_add]; ring

/-- The actual second-cumulant channel has a polynomial rough bound with
constant and degree chosen before N, including moving spectral parameters. -/
theorem actualSecondCumulantTuple_uniform_growth {d n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : ℕ → Fin n → TwoResolventTraceData d)
    (m : ℕ) (i : Fin n) (φ : ℕ → InternalMatrix d →L[ℂ] ℂ)
    (C K CB P₀ : ℝ) (r : ℕ) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ N j, (∑ a, ∑ b, ‖(T N j).Ba a b‖) ≤ CB)
    (hD : ∀ N j, (∑ a, ∑ b, ‖(T N j).Bb a b‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ a b, ‖U a b‖ ≤ A) →
      ‖physicalWordFunctional (normalizedPhysicalTraceFunctional N (φ N))
        (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ N, 0 < N → ∀ j, ∀ (z : EntryIndex k N → ℂ) (b : Bool) a b',
      ‖((P.evaluate (if b then (T N j).zt else (T N j).zs) (hermitianMatricesFromEntries z))⁻¹) a b'‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ s : ℕ, ∀ N, 0 < N → ∀ (z : EntryIndex k N → ℂ),
      ‖W.actualSecondCumulantTuple P p hP (T N i) (List.ofFn (T N)) m (φ N) z‖ ≤
        A*((N : ℝ)*entryNormEnvelope z)^s := by
  let Q : Finset (ℕ × ℕ) := {(0,0),(1,0),(0,1)}
  let Aq := fun q => actualWordRoughConstant (d := d) K CB P₀ q*(max 1 C)^actualWordRoughDegree q
  let sq := fun q => r*actualWordRoughDegree q+1
  let A := ∑ q ∈ Q, Aq q
  let s := ∑ q ∈ Q, sq q
  have hAq (q) : 0 ≤ Aq q := mul_nonneg
    (actualWordRoughConstant_nonneg K CB P₀ q hK hCB hP₀) (pow_nonneg (by positivity) _)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun q _ => hAq q)
  have hκ := add_nonneg (W.entryCumulantBudget_nonneg (1,0)) (W.entryCumulantBudget_nonneg (0,1))
  refine ⟨2*(k : ℝ)*(W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*
    A*(1+n*A)^(2*m)*(A+2*m*n*A),by positivity,(2*m+2)*s+2,?_⟩
  intro N hN z
  have hR : 1 ≤ (N : ℝ)*entryNormEnvelope z :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (entryNormEnvelope_one_le z)
  have hg (j) (v : EntryIndex k N × Bool) (q : ℕ × ℕ) (hq : q ∈ Q) :
      ‖actualTraceDerivative P p hP (T N j) q z v‖ ≤ A*((N : ℝ)*entryNormEnvelope z)^s :=
    (actualTraceDerivative_uniform_bound P p hP (T N j) v z C K CB P₀ r hK hCB hP₀ hN
      hKentries (hB N j) (hD N j) (hrough N hN j z) q).trans
      (finite_atom_growth_bound Q Aq sq hAq _ hR q hq)
  apply W.actualSecondCumulantTuple_polynomial_bound P p hP (T N) m i (φ N) z hN A s hA
  · intro v
    exact (actualCoefficientDerivative_uniform_bound P p hP (T N i) (φ N) v z C K CB P₀ r
      hK hCB hP₀ hN hKentries (hB N i) (hφ N hN v) (hrough N hN i z) (0,0)).trans
      (finite_atom_growth_bound Q Aq sq hAq _ hR (0,0) (by simp [Q]))
  · intro v j
    have he : replaceEntry v.1 (z v.1) (fun a : OtherEntry v.1 => z a) = z :=
      replaceEntry_original (fun j z => z j) v.1 z
    have hz := hg j v (0,0) (by simp [Q])
    unfold actualTraceDerivative entryJetObservable at hz
    rw [TwoResolventTraceData.jet_value,he] at hz
    exact hz
  · intro v j
    exact hg j v (if v.2 then (0,1) else (1,0)) (by cases v.2 <;> simp [Q])

end WignerInput
end PolynomialWigner
