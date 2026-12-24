import PolynomialWigner.SchurPolynomialGrowth

/-! Polynomial Schur bounds whose constants and exponents are independent
of the physical matrix size. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1000000

def scaledEntryEnvelope {k : ℕ} (N : ℕ) (x : EntryIndex k N → ℂ) : ℝ :=
  (N : ℝ) * entryNormEnvelope x

theorem scaledEntryEnvelope_one_le {k N : ℕ} (hN : 0 < N)
    (x : EntryIndex k N → ℂ) : 1 ≤ scaledEntryEnvelope N x := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact one_le_mul_of_one_le_of_one_le hn (entryNormEnvelope_one_le x)

theorem natCast_le_scaledEntryEnvelope {k N : ℕ} (x : EntryIndex k N → ℂ) :
    (N : ℝ) ≤ scaledEntryEnvelope N x := by
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (entryNormEnvelope_one_le x)

/-- The constants are chosen before the matrix size and all matrix indices. -/
def UniformEntryBound (k : ℕ) (I J : ℕ → Type*)
    (A : ∀ N, (EntryIndex k N → ℂ) → Matrix (I N) (J N) ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ N, 0 < N → ∀ x i j,
    ‖A N x i j‖ ≤ C * scaledEntryEnvelope N x ^ m

namespace UniformEntryBound
variable {k : ℕ} {I J K : ℕ → Type*}
    {A B : ∀ N, (EntryIndex k N → ℂ) → Matrix (I N) (J N) ℂ}

theorem of_bound (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ N, 0 < N → ∀ x i j, ‖A N x i j‖ ≤ C) :
    UniformEntryBound k I J A := ⟨C,hC,0,by simpa using hA⟩

theorem zero : UniformEntryBound k I J (fun _ _ => 0) :=
  of_bound 0 le_rfl (by simp)

theorem neg (hA : UniformEntryBound k I J A) :
    UniformEntryBound k I J (fun N x => -A N x) := by
  obtain ⟨C,hC,m,hA⟩ := hA
  exact ⟨C,hC,m,fun N hN x i j => by simpa using hA N hN x i j⟩

theorem conjTranspose (hA : UniformEntryBound k I J A) :
    UniformEntryBound k J I (fun N x => (A N x).conjTranspose) := by
  obtain ⟨C,hC,m,hA⟩ := hA
  exact ⟨C,hC,m,fun N hN x i j => by simpa using hA N hN x j i⟩

theorem add (hA : UniformEntryBound k I J A) (hB : UniformEntryBound k I J B) :
    UniformEntryBound k I J (fun N x => A N x + B N x) := by
  obtain ⟨C,hC,m,hA⟩ := hA
  obtain ⟨D,hD,n,hB⟩ := hB
  refine ⟨C+D,add_nonneg hC hD,m+n,fun N hN x i j => ?_⟩
  have hR := scaledEntryEnvelope_one_le hN x
  exact (norm_add_le _ _).trans ((add_le_add (hA N hN x i j) (hB N hN x i j)).trans (by
    calc
      _ ≤ C*scaledEntryEnvelope N x^(m+n)+D*scaledEntryEnvelope N x^(m+n) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_right m n)) hC)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_left n m)) hD)
      _ = _ := by ring))

theorem smul (c : ℂ) (hA : UniformEntryBound k I J A) :
    UniformEntryBound k I J (fun N x => c • A N x) := by
  obtain ⟨C,hC,m,hA⟩ := hA
  refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) hC,m,fun N hN x i j => ?_⟩
  simpa only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left (hA N hN x i j) (norm_nonneg c)

theorem mul [∀ N, Fintype (J N)]
    {B : ∀ N, (EntryIndex k N → ℂ) → Matrix (J N) (K N) ℂ}
    (hA : UniformEntryBound k I J A) (hB : UniformEntryBound k J K B)
    (D : ℝ) (hD : 0 ≤ D) (hc : ∀ N, (Fintype.card (J N) : ℝ) ≤ D*N) :
    UniformEntryBound k I K (fun N x => A N x * B N x) := by
  obtain ⟨C,hC,m,hA⟩ := hA
  obtain ⟨E,hE,n,hB⟩ := hB
  refine ⟨D*C*E,by positivity,m+n+1,fun N hN x i j => ?_⟩
  have hR := zero_le_one.trans (scaledEntryEnvelope_one_le hN x)
  calc
    _ ≤ ∑ l, ‖A N x i l * B N x l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : J N, (C*scaledEntryEnvelope N x^m)*(E*scaledEntryEnvelope N x^n) := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul]
      exact mul_le_mul (hA N hN x i l) (hB N hN x l j) (norm_nonneg _) (by positivity)
    _ = (Fintype.card (J N) : ℝ)*(C*E*scaledEntryEnvelope N x^(m+n)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_add]
      ring
    _ ≤ (D*scaledEntryEnvelope N x)*(C*E*scaledEntryEnvelope N x^(m+n)) :=
      mul_le_mul_of_nonneg_right ((hc N).trans (mul_le_mul_of_nonneg_left
        (natCast_le_scaledEntryEnvelope x) hD)) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem submatrix {I' J' : ℕ → Type*} (hA : UniformEntryBound k I J A)
    (e : ∀ N, I' N → I N) (f : ∀ N, J' N → J N) :
    UniformEntryBound k I' J' (fun N x => (A N x).submatrix (e N) (f N)) := by
  obtain ⟨C,hC,m,hA⟩ := hA
  exact ⟨C,hC,m,fun N hN x i j => hA N hN x (e N i) (f N j)⟩

theorem fromBlocks {I' J' : ℕ → Type*}
    {B : ∀ N, (EntryIndex k N → ℂ) → Matrix (I N) (J' N) ℂ}
    {C : ∀ N, (EntryIndex k N → ℂ) → Matrix (I' N) (J N) ℂ}
    {D : ∀ N, (EntryIndex k N → ℂ) → Matrix (I' N) (J' N) ℂ}
    (ha : UniformEntryBound k I J A) (hb : UniformEntryBound k I J' B)
    (hc : UniformEntryBound k I' J C) (hd : UniformEntryBound k I' J' D) :
    UniformEntryBound k (fun N => I N ⊕ I' N) (fun N => J N ⊕ J' N)
      (fun N x => Matrix.fromBlocks (A N x) (B N x) (C N x) (D N x)) := by
  obtain ⟨a,ha,m,hA⟩ := ha
  obtain ⟨b,hb,n,hB⟩ := hb
  obtain ⟨c,hc,p,hC⟩ := hc
  obtain ⟨d,hd,q,hD⟩ := hd
  refine ⟨a+b+c+d,by positivity,m+n+p+q,fun N hN x i j => ?_⟩
  have hR := scaledEntryEnvelope_one_le hN x
  have hpow : 0 ≤ scaledEntryEnvelope N x^(m+n+p+q) := by positivity
  cases i <;> cases j
  · exact (hA N hN x _ _).trans (mul_le_mul
      (by linarith : a ≤ a+b+c+d) (pow_le_pow_right₀ hR (by omega)) (by positivity) (by positivity))
  · exact (hB N hN x _ _).trans (mul_le_mul
      (by linarith : b ≤ a+b+c+d) (pow_le_pow_right₀ hR (by omega)) (by positivity) (by positivity))
  · exact (hC N hN x _ _).trans (mul_le_mul
      (by linarith : c ≤ a+b+c+d) (pow_le_pow_right₀ hR (by omega)) (by positivity) (by positivity))
  · exact (hD N hN x _ _).trans (mul_le_mul
      (by linarith : d ≤ a+b+c+d) (pow_le_pow_right₀ hR (by omega)) (by positivity) (by positivity))

theorem fromRows {I' : ℕ → Type*}
    {B : ∀ N, (EntryIndex k N → ℂ) → Matrix (I' N) (J N) ℂ}
    (ha : UniformEntryBound k I J A) (hb : UniformEntryBound k I' J B) :
    UniformEntryBound k (fun N => I N ⊕ I' N) J
      (fun N x => Matrix.fromRows (A N x) (B N x)) := by
  obtain ⟨a,ha,m,hA⟩ := ha
  obtain ⟨b,hb,n,hB⟩ := hb
  refine ⟨a+b,add_nonneg ha hb,m+n,fun N hN x i j => ?_⟩
  have hR := scaledEntryEnvelope_one_le hN x
  cases i with
  | inl i => exact (hA N hN x i j).trans (mul_le_mul (by linarith)
      (pow_le_pow_right₀ hR (Nat.le_add_right m n)) (by positivity) (by positivity))
  | inr i => exact (hB N hN x i j).trans (mul_le_mul (by linarith)
      (pow_le_pow_right₀ hR (Nat.le_add_left n m)) (by positivity) (by positivity))

theorem one [∀ N, DecidableEq (I N)] :
    UniformEntryBound k I I (fun _ _ => 1) := by
  apply of_bound 1 zero_le_one
  intro N _ x i j
  simp only [Matrix.one_apply]
  split_ifs <;> simp

end UniformEntryBound

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem UniformEntryBound.opNorm {k : ℕ} {I : ℕ → Type*}
    [∀ N, Fintype (I N)] [∀ N, DecidableEq (I N)]
    {A : ∀ N, (EntryIndex k N → ℂ) → Matrix (I N) (I N) ℂ}
    (hA : UniformEntryBound k I I A) (D : ℝ) (hD : 0 ≤ D)
    (hc : ∀ N, (Fintype.card (I N) : ℝ) ≤ D*N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ N, 0 < N → ∀ x,
      ‖A N x‖ ≤ C*(N : ℝ)^m*entryNormEnvelope x^m := by
  obtain ⟨C,hC,m,hA⟩ := hA
  refine ⟨D*C,mul_nonneg hD hC,m+1,fun N hN x => ?_⟩
  have hR := zero_le_one.trans (scaledEntryEnvelope_one_le hN x)
  have hb : ‖A N x‖ ≤ D*C*scaledEntryEnvelope N x^(m+1) := by
    apply matrix_opNorm_le_row_sum _ _ (by positivity)
    intro i
    calc
      (∑ j, ‖A N x i j‖) ≤ ∑ _j : I N, C*scaledEntryEnvelope N x^m :=
        Finset.sum_le_sum (fun j _ => hA N hN x i j)
      _ = (Fintype.card (I N) : ℝ)*(C*scaledEntryEnvelope N x^m) := by simp
      _ ≤ (D*scaledEntryEnvelope N x)*(C*scaledEntryEnvelope N x^m) :=
        mul_le_mul_of_nonneg_right ((hc N).trans (mul_le_mul_of_nonneg_left
          (natCast_le_scaledEntryEnvelope x) hD)) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  simpa only [scaledEntryEnvelope, mul_pow, mul_assoc] using hb

/-- The exponent in this fixed-size bound is inherited from the uniform
family estimate, and therefore does not grow with the number of entries. -/
theorem UniformEntryBound.opNorm_polynomial {k : ℕ} {I : ℕ → Type*}
    [∀ N, Fintype (I N)] [∀ N, DecidableEq (I N)]
    {A : ∀ N, (EntryIndex k N → ℂ) → Matrix (I N) (I N) ℂ}
    (hA : UniformEntryBound k I I A) (D : ℝ) (hD : 0 ≤ D)
    (hc : ∀ N, (Fintype.card (I N) : ℝ) ≤ D*N) (N : ℕ) (hN : 0 < N) :
    NormPolynomialBound entryNormEnvelope (A N) := by
  obtain ⟨C,hC,m,h⟩ := hA.opNorm D hD hc
  exact ⟨C*(N : ℝ)^m,by positivity,m,h N hN⟩

theorem uniformEntryBound_evalPolynomialMatrix {k : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (P : Matrix ι κ (NCPolynomial k)) :
    UniformEntryBound k (fun N => ι × Fin N) (fun N => κ × Fin N)
      (fun N x => evalPolynomialMatrix P (hermitianMatricesFromEntries x)) := by
  classical
  let m := ∑ i, ∑ j, freePolynomialDegree (P i j)
  let C := ∑ i, ∑ j, freeCoefficientNormSum (P i j)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => freeCoefficientNormSum_nonneg _))
  refine ⟨C,hC,m,fun N hN x i j => ?_⟩
  letI : NeZero N := ⟨by omega⟩
  have hd : freePolynomialDegree (P i.1 j.1) ≤ m := by
    apply (Finset.single_le_sum (fun l _ => Nat.zero_le (freePolynomialDegree (P i.1 l)))
      (Finset.mem_univ j.1)).trans
    exact Finset.single_le_sum (fun l _ => Nat.zero_le (∑ t, freePolynomialDegree (P l t)))
      (Finset.mem_univ i.1)
  have hc : freeCoefficientNormSum (P i.1 j.1) ≤ C := by
    apply (Finset.single_le_sum (fun l _ => freeCoefficientNormSum_nonneg (P i.1 l))
      (Finset.mem_univ j.1)).trans
    exact Finset.single_le_sum (fun l _ => Finset.sum_nonneg
      (fun t _ => freeCoefficientNormSum_nonneg (P l t))) (Finset.mem_univ i.1)
  have hrows (r : Fin k) (a : Fin N) :
      ∑ b, ‖hermitianMatricesFromEntries x r a b‖ ≤ scaledEntryEnvelope N x := by
    exact (Finset.sum_le_sum (fun b _ => hermitianMatricesFromEntries_entry_envelope x r a b)).trans_eq
      (by simp [scaledEntryEnvelope])
  have hb := norm_evalMatrix_le_entry_envelope (P i.1 j.1) (hermitianMatricesFromEntries x)
    (scaledEntryEnvelope N x) (scaledEntryEnvelope_one_le hN x) hrows
  change ‖evalMatrix (P i.1 j.1) (hermitianMatricesFromEntries x) i.2 j.2‖ ≤ _
  exact (matrix_entry_le_opNorm _ i.2 j.2).trans (hb.trans
    (mul_le_mul hc (pow_le_pow_right₀ (scaledEntryEnvelope_one_le hN x) hd)
      (pow_nonneg (zero_le_one.trans (scaledEntryEnvelope_one_le hN x)) _) hC))

theorem PolynomialDescriptor.uniformEntryBound_inverse_family {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p) (ζ : ℕ → ℂ) (hζ : ∀ N, (ζ N).im ≠ 0)
    (M : ℝ) (hM : 0 ≤ M) (bζ : ℕ)
    (hbζ : ∀ N, 0 < N → |(ζ N).im|⁻¹ ≤ M*(N : ℝ)^bζ) :
    UniformEntryBound k (fun N => Fin (Fintype.card (A.index ⊕ A.index)+1) × Fin N)
      (fun N => Fin (Fintype.card (A.index ⊕ A.index)+1) × Fin N)
      (fun N x => (A.pencil.evaluate (ζ N) (hermitianMatricesFromEntries x))⁻¹) := by
  classical
  let X := fun (N : ℕ) (x : EntryIndex k N → ℂ) => hermitianMatricesFromEntries x
  let D := fun (N : ℕ) (x : EntryIndex k N → ℂ) =>
    doubledAuxiliary (evalPolynomialMatrix A.D (X N x))
  let b := fun (N : ℕ) (x : EntryIndex k N → ℂ) =>
    doubledColumn (A.evaluatedRow (X N x)) (A.evaluatedColumn (X N x))
  have hX (N) (x : EntryIndex k N → ℂ) (r : Fin k) :
      ((X N x) r).conjTranspose = (X N x) r := hermitianMatricesFromEntries_hermitian x r
  have hQi (N) (x : EntryIndex k N → ℂ) :
      (D N x)⁻¹ = doubledAuxiliaryInverse (evalPolynomialMatrix A.Q (X N x)) := by
    have h := A.evaluated_inverse (X N x)
    exact Matrix.inv_eq_right_inv (doubledAuxiliary_inverse _ _ h.1 h.2).1
  have hQ : UniformEntryBound k _ _ (fun N x => (D N x)⁻¹) := by
    simp_rw [hQi]
    exact UniformEntryBound.fromBlocks .zero
      (uniformEntryBound_evalPolynomialMatrix A.Q).neg
      (uniformEntryBound_evalPolynomialMatrix A.Q).conjTranspose.neg .zero
  have hu : UniformEntryBound k _ _ (fun N x => A.evaluatedRow (X N x)) :=
    (uniformEntryBound_evalPolynomialMatrix A.u).submatrix (fun _ i => ((),i)) (fun _ => id)
  have hv : UniformEntryBound k _ _ (fun N x => A.evaluatedColumn (X N x)) :=
    (uniformEntryBound_evalPolynomialMatrix A.v).submatrix (fun _ => id) (fun _ i => ((),i))
  have hb : UniformEntryBound k _ _ b :=
    (hu.conjTranspose.smul (1/2)).fromRows hv
  have hcard (N : ℕ) :
      (Fintype.card ((A.index × Fin N) ⊕ (A.index × Fin N)) : ℝ) ≤
        (2*Fintype.card A.index : ℝ)*N := by simp; ring_nf; exact le_rfl
  let V := fun (N : ℕ) (x : EntryIndex k N → ℂ) => schurLift (D N x) (b N x)
  have hV : UniformEntryBound k _ _ V :=
    UniformEntryBound.one.fromRows ((hQ.mul hb (2*Fintype.card A.index) (by positivity) hcard).neg)
  have hBg : UniformEntryBound k _ _
      (fun N x => schurBackground (m := Fin N) (D N x)) :=
    UniformEntryBound.fromBlocks .zero .zero .zero hQ
  let g := fun (N : ℕ) (x : EntryIndex k N → ℂ) => (evalMatrix p (X N x) - ζ N • 1)⁻¹
  have hg : UniformEntryBound k _ _ g := by
    refine ⟨M,hM,bζ+1,fun N hN x i j => ?_⟩
    have hh := hermitian_resolvent_entry_bound (evalMatrix p (X N x))
      (hp N (X N x) (hX N x)) (ζ N) (hζ N) i j
    simp only [Fintype.card_fin] at hh
    apply hh.trans
    calc
      (N : ℝ)*|(ζ N).im|⁻¹ ≤ (N : ℝ)*(M*(N : ℝ)^bζ) :=
        mul_le_mul_of_nonneg_left (hbζ N hN) (Nat.cast_nonneg _)
      _ = M*(N : ℝ)^(bζ+1) := by rw [pow_succ]; ring
      _ ≤ M*scaledEntryEnvelope N x^(bζ+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (natCast_le_scaledEntryEnvelope x) _) hM
  have hfin (N : ℕ) : (Fintype.card (Fin N) : ℝ) ≤ (1 : ℝ)*N := by simp
  have hfull := hBg.add (((hV.mul hg 1 zero_le_one hfin).mul hV.conjTranspose 1 zero_le_one hfin))
  have hSchur : UniformEntryBound k _ _
      (fun N x => (A.evaluatedSchurPencil (ζ N) (X N x))⁻¹) := by
    obtain ⟨C,hC,m,hfull⟩ := hfull
    refine ⟨C,hC,m,fun N hN x i j => ?_⟩
    have hd := A.selfAdjoint_schur hp (X N x) (hX N x)
    have hh := schur_resolvent_decomposition (0 : Matrix (Fin N) (Fin N) ℂ)
      (b N x) (D N x) (by simp) hd.1 hd.2.1 (ζ N) (hζ N)
    rw [hd.2.2] at hh
    have heq : (A.evaluatedSchurPencil (ζ N) (X N x))⁻¹ =
        schurBackground (D N x) + V N x * g N x * (V N x).conjTranspose := by
      simpa only [PolynomialDescriptor.evaluatedSchurPencil, zero_sub, neg_smul] using hh
    change ‖(A.evaluatedSchurPencil (ζ N) (X N x))⁻¹ i j‖ ≤ _
    rw [heq]
    exact hfull N hN x i j
  obtain ⟨C,hC,m,hSchur⟩ := hSchur
  refine ⟨C,hC,m,fun N hN x i j => ?_⟩
  change ‖(A.pencil.evaluate (ζ N) (X N x))⁻¹ i j‖ ≤ _
  rw [A.pencil_evaluate_eq_schur (ζ N) (X N x) (hX N x), Matrix.inv_submatrix_equiv]
  exact hSchur N hN x (A.physicalIndexEquiv i) (A.physicalIndexEquiv j)

/-- Fixed nonreal parameters are a special case of the uniform spectral bound. -/
theorem PolynomialDescriptor.uniformEntryBound_inverse {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p) (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    UniformEntryBound k (fun N => Fin (Fintype.card (A.index ⊕ A.index)+1) × Fin N)
      (fun N => Fin (Fintype.card (A.index ⊕ A.index)+1) × Fin N)
      (fun N x => (A.pencil.evaluate ζ (hermitianMatricesFromEntries x))⁻¹) :=
  A.uniformEntryBound_inverse_family hp (fun _ => ζ) (fun _ => hζ)
    |ζ.im|⁻¹ (by positivity) 0 (fun N _ => by simp)

end PolynomialWigner
