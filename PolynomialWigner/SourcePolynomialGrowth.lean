import PolynomialWigner.ActualProjectedMomentSource

/-! Uniform rough source moments from the original resolvents and genuine jets. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Even when there are no input coordinates, the normalized actual trace
has a uniform rough bound by direct multiplication of the two resolvents. -/
theorem matrixValue_uniform_bound {k d N : ℕ} (P : Pencil k d) (T : TwoResolventTraceData d)
    (z : EntryIndex k N → ℂ) (C CB P₀ : ℝ) (r : ℕ)
    (hC : 0 ≤ C) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀) (hN : 0 < N)
    (hB : (∑ i, ∑ j, ‖T.Ba i j‖) ≤ CB) (hD : (∑ i, ∑ j, ‖T.Bb i j‖) ≤ P₀)
    (hrough : ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then T.zt else T.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r) :
    ‖T.matrixValue P (hermitianMatricesFromEntries z)‖ ≤
      (P₀*C^2*CB)*((N : ℝ)*entryNormEnvelope z)^(2*r+1) := by
  let R := (N : ℝ)*entryNormEnvelope z
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg N) (zero_le_one.trans (entryNormEnvelope_one_le z))
  have hNR : (N : ℝ) ≤ R := le_mul_of_one_le_right (Nat.cast_nonneg N) (entryNormEnvelope_one_le z)
  rw [T.matrixValue_full P]
  apply (projectedPhysicalTrace_entry_bound N hN T.Bb _ ((C*R^r)^2*((N : ℝ)*CB)) (by positivity) ?_).trans
  · apply (mul_le_mul hD (le_refl _) (by positivity) hP₀).trans
    calc
      _ = (P₀*C^2*CB)*(N : ℝ)*R^(2*r) := by rw [mul_pow,←pow_mul]; ring_nf
      _ ≤ (P₀*C^2*CB)*R*R^(2*r) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  · intro i j
    exact norm_two_resolvent_entry_le _ _ _ (C*R^r) ((N : ℝ)*CB) (by positivity)
      (hrough false) (hrough true)
      ((internal_lift_entry_norm_sum N T.Ba).le.trans
        (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg N))) i j

/-- Bounding the finite trace family controls its positive energy with no
physical-dimension factor beyond that of an individual trace. -/
theorem traceSize_uniform_bound {n : ℕ} (t : Fin n → ℂ) (A R : ℝ) (s : ℕ)
    (hR : 1 ≤ R) (ht : ∀ j, ‖t j‖ ≤ A*R^s) :
    regularTraceSize t ≤ (1+n*A)*R^s := by
  apply (regularTraceSize_le_envelope t).trans
  change 1+∑ j, ‖t j‖ ≤ _
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ht j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  nlinarith [one_le_pow₀ hR (n := s)]

/-- The genuine undifferentiated test energy has its exact natural power. -/
theorem norm_actualHighMomentEnergy_le {k d N n : ℕ} (P : Pencil k d)
    (T : Fin n → TwoResolventTraceData d) (m : ℕ) (i : Fin n)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    ‖(T i).matrixValue P X*actualHighMomentTest P (T i) (List.ofFn T) m X‖ ≤
      regularTraceSize (fun j => (T j).matrixValue P X)^(2*m+2) := by
  rw [norm_mul,actualHighMomentTest_ofFn,Complex.ofReal_pow]
  apply (mul_le_mul (norm_le_regularTraceSize (fun j => (T j).matrixValue P X) i)
    (norm_high_moment_test_le (fun j => (T j).matrixValue P X) m i) (norm_nonneg _)
    (zero_le_one.trans (one_le_regularTraceSize _))).trans_eq
  rw [←pow_succ']

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual coordinate sum in the random-pencil defect has uniform
polynomial growth, from the already proved compact jet bounds and D bounds. -/
theorem actualEntryDefectTuple_polynomial_bound {d N n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d)
    (m : ℕ) (i : Fin n) (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ) (hN : 0 < N)
    (A B : ℝ) (a b : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hderiv : ∀ v q, q ∈ cumulantRectangle (2,2) →
      ‖actualEntryMomentDerivative P p hP (T i) (List.ofFn T) m
        (normalizedPhysicalTraceFunctional N φ) v q z‖ ≤ A*((N : ℝ)*entryNormEnvelope z)^a)
    (hsecond : ‖W.actualSecondCumulantTuple P p hP (T i) (List.ofFn T) m φ z‖ ≤
      B*((N : ℝ)*entryNormEnvelope z)^b) :
    ‖W.actualEntryDefectTuple P p hP (T i) (List.ofFn T) m φ z‖ ≤
      (2*(k : ℝ)*(1+W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*A+B)*
        ((N : ℝ)*entryNormEnvelope z)^(a+3+b) := by
  let R := (N : ℝ)*entryNormEnvelope z
  let Cκ := W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1)
  have hκ : 0 ≤ Cκ := add_nonneg (W.entryCumulantBudget_nonneg _) (W.entryCumulantBudget_nonneg _)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hn (entryNormEnvelope_one_le z)
  have hNR : (N : ℝ) ≤ R := le_mul_of_one_le_right (Nat.cast_nonneg N) (entryNormEnvelope_one_le z)
  have hv (v : EntryIndex k N × Bool) :
      ‖(entryCoordinate v.2 (z v.1) : ℂ)*actualEntryMomentDerivative P p hP (T i) (List.ofFn T) m
        (normalizedPhysicalTraceFunctional N φ) v (0,0) z -
      W.entryCoordinateVariance N v*actualEntryMomentDerivative P p hP (T i) (List.ofFn T) m
        (normalizedPhysicalTraceFunctional N φ) v (if v.2 then (0,1) else (1,0)) z‖ ≤ (1+Cκ)*A*R^(a+1) := by
    have hc : ‖(entryCoordinate v.2 (z v.1) : ℂ)‖ ≤ R :=
      (norm_entryCoordinate_le v.2 (z v.1)).trans ((norm_le_entryNormEnvelope z v.1).trans
        (le_mul_of_one_le_left (zero_le_one.trans (entryNormEnvelope_one_le z)) hn))
    have hvar : ‖W.entryCoordinateVariance N v‖ ≤ Cκ :=
      (W.entryCoordinateVariance_bound N hN v).trans
        (mul_le_of_le_one_right hκ (inv_le_one_of_one_le₀ hn))
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    apply (add_le_add (mul_le_mul hc (hderiv v (0,0) (by rw [mem_cumulantRectangle]; omega)) (norm_nonneg _) (zero_le_one.trans hR))
      (mul_le_mul hvar (hderiv v _ (by cases v.2 <;> rw [mem_cumulantRectangle] <;> norm_num)) (norm_nonneg _) hκ)).trans
    change R*(A*R^a)+Cκ*(A*R^a) ≤ _
    have hh := mul_le_mul_of_nonneg_left hR (mul_nonneg hκ (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) a)))
    rw [pow_succ]
    nlinarith
  have hsum : ‖∑ v : EntryIndex k N × Bool,
      ((entryCoordinate v.2 (z v.1) : ℂ)*actualEntryMomentDerivative P p hP (T i) (List.ofFn T) m
        (normalizedPhysicalTraceFunctional N φ) v (0,0) z-
        W.entryCoordinateVariance N v*actualEntryMomentDerivative P p hP (T i) (List.ofFn T) m
          (normalizedPhysicalTraceFunctional N φ) v (if v.2 then (0,1) else (1,0)) z)‖ ≤
      (2*(k : ℝ)*(1+Cκ)*A)*R^(a+3) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ (Fintype.card (EntryIndex k N × Bool) : ℝ)*((1+Cκ)*A*R^(a+1)) := by
        simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
          Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hv v)
      _ ≤ ((2*k*N^2 : ℕ) : ℝ)*((1+Cκ)*A*R^(a+1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_entryCoordinates_le k N) (by positivity)
      _ = (2*(k : ℝ)*(1+Cκ)*A)*(N : ℝ)^2*R^(a+1) := by push_cast; ring
      _ ≤ (2*(k : ℝ)*(1+Cκ)*A)*R^2*R^(a+1) := by gcongr
      _ = _ := by rw [show a+3=2+(a+1) by omega,pow_add]; ring
  unfold actualEntryDefectTuple
  apply (norm_add_le _ _).trans
  apply (add_le_add hsum hsecond).trans
  change (2*(k : ℝ)*(1+Cκ)*A)*R^(a+3)+B*R^b ≤ _
  have hc : 0 ≤ 2*(k : ℝ)*(1+Cκ)*A := by positivity
  have hh := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega : a+3 ≤ a+3+b)) hc)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega : b ≤ a+3+b)) hB)
  apply hh.trans_eq
  dsimp [Cκ,R]
  ring

/-- The entire genuine entry defect has a uniform polynomial envelope;
the constants precede the physical dimension and the random tuple. -/
theorem actualEntryDefectTuple_uniform_growth {d n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : ℕ → Fin n → TwoResolventTraceData d)
    (m : ℕ) (i : Fin n) (φ : ℕ → InternalMatrix d →L[ℂ] ℂ)
    (C K CB P₀ : ℝ) (r : ℕ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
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
      ‖W.actualEntryDefectTuple P p hP (T N i) (List.ofFn (T N)) m (φ N) z‖ ≤
        A*((N : ℝ)*entryNormEnvelope z)^s := by
  obtain ⟨B,hB₀,b,hsecond⟩ := W.actualSecondCumulantTuple_uniform_growth P p hP T m i φ
    C K CB P₀ r hK hCB hP₀ hKentries hB hD hφ hrough
  let A := actualMomentRoughConstant (d := d) K CB P₀ n m 1 *
    (max 1 C)^actualMomentRoughDegree n m 1
  let a := r*actualMomentRoughDegree n m 1+2*m+2
  have hA : 0 ≤ A := mul_nonneg
    (actualMomentRoughConstant_nonneg K CB P₀ n m 1 hK hCB hP₀) (pow_nonneg (by positivity) _)
  have hκ₁ := W.entryCumulantBudget_nonneg (1,0)
  have hκ₂ := W.entryCumulantBudget_nonneg (0,1)
  refine ⟨2*(k : ℝ)*(1+W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*A+B,
    by positivity,a+3+b,?_⟩
  intro N hN z
  apply W.actualEntryDefectTuple_polynomial_bound P p hP (T N) m i (φ N) z hN A B a b hA hB₀
    ?_ (hsecond N hN z)
  intro v q hq
  apply (norm_derivative_at_original_le_majorant _
    (fun q => continuous_actualEntryMomentDerivative P p hP (T N i) (List.ofFn (T N)) m
      (normalizedPhysicalTraceFunctional N (φ N)) v q) v.1 1 q hq z).trans
  have hB' : ∀ S ∈ T N i::List.ofFn (T N), (∑ a, ∑ b, ‖S.Ba a b‖) ≤ CB := by
    intro S hS
    rcases List.mem_cons.mp hS with hS | hS
    · subst S; exact hB N i
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hS; exact hB N j
  have hD' : ∀ S ∈ T N i::List.ofFn (T N), (∑ a, ∑ b, ‖S.Bb a b‖) ≤ P₀ := by
    intro S hS
    rcases List.mem_cons.mp hS with hS | hS
    · subst S; exact hD N i
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hS; exact hD N j
  have hg : ∀ S ∈ T N i::List.ofFn (T N), ∀ (z : EntryIndex k N → ℂ) (b : Bool) a b',
      ‖((P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) a b'‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r := by
    intro S hS z b' a' b''
    rcases List.mem_cons.mp hS with hS | hS
    · subst S; exact hrough N hN i z b' a' b''
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hS; exact hrough N hN j z b' a' b''
  simpa only [List.length_ofFn,A,a] using actualEntryMomentMajorant_uniform_bound_at P p hP
    (T N i) (List.ofFn (T N)) m 1 (normalizedPhysicalTraceFunctional N (φ N))
    C K CB P₀ r hC hK hCB hP₀ hN hKentries hB' hD' (hφ N hN) hg v z

/-- The projected Dyson source inherits uniform rough moments from the actual
resolvents. No source estimate or integrability assumption is introduced. -/
theorem actualProjectedSourceTuple_uniform_growth {d n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : ℕ → Fin n → TwoResolventTraceData d)
    (m : ℕ) (i : Fin n) (φ : ℕ → InternalMatrix d →L[ℂ] ℂ)
    (C K CB P₀ : ℝ) (r : ℕ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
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
      ‖W.actualProjectedSourceTuple P p hP (T N i) (List.ofFn (T N)) m (φ N) z‖ ≤
        A*((N : ℝ)*entryNormEnvelope z)^s := by
  obtain ⟨A,hA,a,hdefect⟩ := W.actualEntryDefectTuple_uniform_growth P p hP T m i φ
    C K CB P₀ r hC hK hCB hP₀ hKentries hB hD hφ hrough
  let B := (1+n*(P₀*C^2*CB))^(2*m+2)
  let b := (2*r+1)*(2*m+2)
  have hB₀ : 0 ≤ B := by positivity
  refine ⟨B+A,by positivity,b+a,?_⟩
  intro N hN z
  let R := (N : ℝ)*entryNormEnvelope z
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (entryNormEnvelope_one_le z)
  have ht (j) := matrixValue_uniform_bound P (T N j) z C CB P₀ r hC hCB hP₀ hN
    (hB N j) (hD N j) (hrough N hN j z)
  have hZ := traceSize_uniform_bound (fun j => (T N j).matrixValue P (hermitianMatricesFromEntries z))
    (P₀*C^2*CB) R (2*r+1) hR ht
  have henergy := (norm_actualHighMomentEnergy_le P (T N) m i (hermitianMatricesFromEntries z)).trans
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_regularTraceSize _)) hZ (2*m+2))
  have he : ‖(T N i).matrixValue P (hermitianMatricesFromEntries z)*
      actualHighMomentTest P (T N i) (List.ofFn (T N)) m (hermitianMatricesFromEntries z)‖ ≤ B*R^b := by
    simpa only [B,b,mul_pow,←pow_mul] using henergy
  unfold actualProjectedSourceTuple
  apply (norm_sub_le _ _).trans
  apply (add_le_add he (hdefect N hN z)).trans
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega : b ≤ b+a)) hB₀)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega : a ≤ b+a)) hA)
  exact hh.trans_eq (by ring)

end WignerInput
end PolynomialWigner
