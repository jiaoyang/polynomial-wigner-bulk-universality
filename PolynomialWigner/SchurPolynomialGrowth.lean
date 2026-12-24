import PolynomialWigner.PolynomialGrowth
import PolynomialWigner.JetPolynomialGrowth
import PolynomialWigner.Overlaps
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Rough polynomial bounds for the actual generalized resolvent. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace PolynomialWigner

namespace NormPolynomialBound
variable {Z : Type*} {R : Z → ℝ}

theorem neg {A : Type*} [NormedAddCommGroup A] {f : Z → A}
    (hf : NormPolynomialBound R f) : NormPolynomialBound R (fun z => -f z) := by
  obtain ⟨C, hC, m, hf⟩ := hf
  exact ⟨C, hC, m, fun z => by simpa using hf z⟩

theorem sum {ι A : Type*} [NormedAddCommGroup A] (s : Finset ι)
    (f : ι → Z → A) (hR : ∀ z, 1 ≤ R z)
    (hf : ∀ i ∈ s, NormPolynomialBound R (f i)) :
    NormPolynomialBound R (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (R := R) (0 : A))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))) hR

theorem norm {A : Type*} [NormedAddCommGroup A] {f : Z → A}
    (hf : NormPolynomialBound R f) : NormPolynomialBound R (fun z => ‖f z‖) := by
  obtain ⟨C,hC,m,hf⟩ := hf
  exact ⟨C,hC,m,fun z => by simpa using hf z⟩

theorem matrix_mul_entry {ι κ ν : Type*} [Fintype κ]
    (A : Z → Matrix ι κ ℂ) (B : Z → Matrix κ ν ℂ) (hR : ∀ z, 1 ≤ R z)
    (hA : ∀ i j, NormPolynomialBound R (fun z => A z i j))
    (hB : ∀ i j, NormPolynomialBound R (fun z => B z i j)) (i : ι) (j : ν) :
    NormPolynomialBound R (fun z => (A z * B z) i j) := by
  exact sum Finset.univ (fun l z => A z i l * B z l j) hR
    (fun l _ => (hA i l).mul (hB l j) hR)

attribute [local instance] Matrix.linftyOpNormedRing

theorem matrix_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    (A : Z → Matrix n n ℂ) (hR : ∀ z, 1 ≤ R z)
    (hA : ∀ i j, NormPolynomialBound R (fun z => A z i j)) :
    NormPolynomialBound R A := by
  classical
  choose C hC m hf using hA
  let d := ∑ i, ∑ j, m i j
  let K := ∑ i, ∑ j, C i j
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hC i j))
  refine ⟨K,hK,d,fun z => ?_⟩
  have hd (i j : n) : m i j ≤ d := by
    apply (Finset.single_le_sum (fun l _ => Nat.zero_le (m i l)) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (fun l _ => Nat.zero_le (∑ t, m l t)) (Finset.mem_univ i)
  have hb (i j : n) : ‖A z i j‖ ≤ C i j * R z^d :=
    (hf i j z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hR z) (hd i j)) (hC i j))
  apply matrix_opNorm_le_row_sum _ _ (mul_nonneg hK (pow_nonneg (zero_le_one.trans (hR z)) _))
  intro i
  calc
    (∑ j, ‖A z i j‖) ≤ ∑ j, C i j * R z^d := Finset.sum_le_sum (fun j _ => hb i j)
    _ = (∑ j, C i j) * R z^d := by rw [Finset.sum_mul]
    _ ≤ K * R z^d := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun j _ => hC l j)) (Finset.mem_univ i))
      (pow_nonneg (zero_le_one.trans (hR z)) _)

end NormPolynomialBound

section Hermitian
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A deliberately coarse dimension-polynomial bound, valid for every
Hermitian matrix without a high-probability assumption. -/
theorem hermitian_resolvent_entry_bound (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (z : ℂ) (hz : z.im ≠ 0) (i j : n) :
    ‖(H - z • 1)⁻¹ i j‖ ≤ Fintype.card n * |z.im|⁻¹ := by
  rw [hermitian_resolvent_spectral H hH z hz]
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  simp only [← Matrix.mul_apply, Matrix.mul_diagonal]
  apply (norm_sum_le _ _).trans
  calc
    (∑ l, ‖((hH.eigenvectorUnitary : Matrix n n ℂ) i l *
      ((hH.eigenvalues l : ℂ) - z)⁻¹) * star ((hH.eigenvectorUnitary : Matrix n n ℂ) j l)‖) ≤
        ∑ _l : n, |z.im|⁻¹ := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul, norm_mul, norm_star, norm_inv]
      have hu := entry_norm_bound_of_unitary hH.eigenvectorUnitary.property i l
      have hv := entry_norm_bound_of_unitary hH.eigenvectorUnitary.property j l
      have him : |z.im| ≤ ‖(hH.eigenvalues l : ℂ) - z‖ := by
        simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
          Complex.abs_im_le_norm ((hH.eigenvalues l : ℂ) - z)
      have hd := inv_le_inv₀ (lt_of_lt_of_le (abs_pos.mpr hz) him) (abs_pos.mpr hz) |>.mpr him
      calc
        _ ≤ (1 * |z.im|⁻¹) * 1 :=
          mul_le_mul (mul_le_mul hu hd (by positivity) zero_le_one) hv
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := by simp

end Hermitian

section Reconstructed
variable {k N : ℕ}

theorem norm_hermitianEntryProjection_le (x : EntryIndex k N → ℂ) (a : EntryIndex k N) :
    ‖hermitianEntryProjection x a‖ ≤ ‖x a‖ := by
  unfold hermitianEntryProjection
  split_ifs
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_re_le_norm (x a)
  · exact le_rfl

theorem hermitianMatricesFromEntries_entry_envelope (x : EntryIndex k N → ℂ)
    (r : Fin k) (i j : Fin N) :
    ‖hermitianMatricesFromEntries x r i j‖ ≤ entryNormEnvelope x := by
  unfold hermitianMatricesFromEntries matricesFromEntries
  split_ifs with hij
  · exact (norm_hermitianEntryProjection_le x _).trans (norm_le_entryNormEnvelope x _)
  · rw [norm_star]
    exact (norm_hermitianEntryProjection_le x _).trans (norm_le_entryNormEnvelope x _)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Actual polynomial evaluation at an arbitrary Hermitian entry tuple is
polynomially bounded in the finite entry envelope. -/
theorem polynomialBound_evalMatrix [NeZero N] (p : NCPolynomial k) :
    NormPolynomialBound (entryNormEnvelope (ι := EntryIndex k N))
      (fun x => evalMatrix p (hermitianMatricesFromEntries x)) := by
  refine ⟨freeCoefficientNormSum p * (N : ℝ)^freePolynomialDegree p,
    mul_nonneg (freeCoefficientNormSum_nonneg p) (by positivity), freePolynomialDegree p, ?_⟩
  intro x
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have hR := entryNormEnvelope_one_le x
  have h := norm_evalMatrix_le_entry_envelope p (hermitianMatricesFromEntries x)
    ((N : ℝ)*entryNormEnvelope x) (by nlinarith)
    (fun r i => by
      calc
        (∑ j, ‖hermitianMatricesFromEntries x r i j‖) ≤ ∑ _j : Fin N, entryNormEnvelope x :=
          Finset.sum_le_sum (fun j _ => hermitianMatricesFromEntries_entry_envelope x r i j)
        _ = _ := by simp)
  apply h.trans_eq
  rw [mul_pow]
  ring

theorem polynomialBound_evalMatrix_entry [NeZero N] (p : NCPolynomial k) (i j : Fin N) :
    NormPolynomialBound (entryNormEnvelope (ι := EntryIndex k N))
      (fun x => evalMatrix p (hermitianMatricesFromEntries x) i j) := by
  obtain ⟨C,hC,m,hf⟩ := polynomialBound_evalMatrix (N := N) p
  exact ⟨C,hC,m,fun x => (matrix_entry_le_opNorm _ i j).trans (hf x)⟩

end Reconstructed

section Descriptor
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {k N : ℕ} [NeZero N] {p : NCPolynomial k}

/-- The constructed polynomial Schur pencil has genuine polynomial growth
on every Hermitian entry tuple, without exceptional events. -/
theorem PolynomialDescriptor.polynomialBound_inverse
    (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p) (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    NormPolynomialBound (entryNormEnvelope (ι := EntryIndex k N))
      (fun x => (A.pencil.evaluate ζ (hermitianMatricesFromEntries x))⁻¹) := by
  classical
  let X := fun x : EntryIndex k N → ℂ => hermitianMatricesFromEntries x
  let R := entryNormEnvelope (ι := EntryIndex k N)
  have hR : ∀ x, 1 ≤ R x := entryNormEnvelope_one_le
  let D := fun x => doubledAuxiliary (evalPolynomialMatrix A.D (X x))
  let b := fun x => doubledColumn (A.evaluatedRow (X x)) (A.evaluatedColumn (X x))
  have hX (x) (r : Fin k) : ((X x) r).conjTranspose = (X x) r :=
    hermitianMatricesFromEntries_hermitian x r
  have hschur (x) := A.selfAdjoint_schur hp (X x) (hX x)
  have hQi (x) : (D x)⁻¹ = doubledAuxiliaryInverse (evalPolynomialMatrix A.Q (X x)) := by
    have h := A.evaluated_inverse (X x)
    exact Matrix.inv_eq_right_inv (doubledAuxiliary_inverse _ _ h.1 h.2).1
  have hQ : ∀ i j, NormPolynomialBound R (fun x => (D x)⁻¹ i j) := by
    intro i j
    simp_rw [hQi]
    cases i with
    | inl i =>
      cases j with
      | inl j => exact .constant 0
      | inr j => exact (polynomialBound_evalMatrix_entry (A.Q i.1 j.1) i.2 j.2).neg
    | inr i =>
      cases j with
      | inl j => exact ((polynomialBound_evalMatrix_entry (A.Q j.1 i.1) j.2 i.2).conjugate).neg
      | inr j => exact .constant 0
  have hb : ∀ i j, NormPolynomialBound R (fun x => b x i j) := by
    intro i j
    cases i with
    | inl i =>
      exact (NormPolynomialBound.constant (R := R) (1/2 : ℂ)).mul
        (polynomialBound_evalMatrix_entry (A.u () i.1) j i.2).conjugate hR
    | inr i => exact polynomialBound_evalMatrix_entry (A.v i.1 ()) i.2 j
  let V := fun x => schurLift (D x) (b x)
  have hV : ∀ i j, NormPolynomialBound R (fun x => V x i j) := by
    intro i j
    cases i with
    | inl i => exact .constant ((1 : Matrix (Fin N) (Fin N) ℂ) i j)
    | inr i => exact (NormPolynomialBound.matrix_mul_entry (fun x => (D x)⁻¹) b hR hQ hb i j).neg
  have hVs : ∀ i j, NormPolynomialBound R (fun x => (V x).conjTranspose i j) := by
    intro i j
    exact (hV j i).conjugate
  have hBg : ∀ i j, NormPolynomialBound R (fun x => schurBackground (m := Fin N) (D x) i j) := by
    intro i j
    cases i <;> cases j
    · exact .constant 0
    · exact .constant 0
    · exact .constant 0
    · exact hQ _ _
  let g := fun x => (evalMatrix p (X x) - ζ • 1)⁻¹
  have hg : ∀ i j, NormPolynomialBound R (fun x => g x i j) := by
    intro i j
    refine ⟨(N : ℝ)*|ζ.im|⁻¹, by positivity, 0, fun x => ?_⟩
    simpa only [pow_zero, mul_one, Fintype.card_fin] using
      hermitian_resolvent_entry_bound (evalMatrix p (X x)) (hp N (X x) (hX x)) ζ hζ i j
  have hVG := NormPolynomialBound.matrix_mul_entry V g hR hV hg
  have hVGV := NormPolynomialBound.matrix_mul_entry (fun x => V x * g x)
    (fun x => (V x).conjTranspose) hR hVG hVs
  have hfull : ∀ i j, NormPolynomialBound R (fun x => (A.evaluatedSchurPencil ζ (X x))⁻¹ i j) := by
    intro i j
    have hf := (hBg i j).add (hVGV i j) hR
    have heq (x) : (A.evaluatedSchurPencil ζ (X x))⁻¹ =
        schurBackground (D x) + V x * g x * (V x).conjTranspose := by
      have hd := hschur x
      have hh := schur_resolvent_decomposition (0 : Matrix (Fin N) (Fin N) ℂ)
        (b x) (D x) (by simp) hd.1 hd.2.1 ζ hζ
      rw [hd.2.2] at hh
      simpa only [PolynomialDescriptor.evaluatedSchurPencil, zero_sub, neg_smul] using hh
    simpa only [heq, Matrix.add_apply] using hf
  apply NormPolynomialBound.matrix_of_entries _ hR
  intro i j
  have heq (x) : (A.pencil.evaluate ζ (X x))⁻¹ i j =
      (A.evaluatedSchurPencil ζ (X x))⁻¹ (A.physicalIndexEquiv i) (A.physicalIndexEquiv j) := by
    rw [A.pencil_evaluate_eq_schur ζ (X x) (hX x), Matrix.inv_submatrix_equiv]
    rfl
  change NormPolynomialBound R (fun x => (A.pencil.evaluate ζ (X x))⁻¹ i j)
  simpa only [heq] using hfull (A.physicalIndexEquiv i) (A.physicalIndexEquiv j)

end Descriptor
end PolynomialWigner
