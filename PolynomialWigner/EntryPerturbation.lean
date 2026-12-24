import PolynomialWigner.EntryConditioning
import PolynomialWigner.Covariance
import PolynomialWigner.Regularity

/-!
# Actual frozen-entry affine pencils

Replacing one upper-triangular complex entry changes the Hermitian matrix
linearly in its real and imaginary coordinates. Applying the polynomial's
linear pencil gives exactly the two directions used by the mixed resolvent
jet and by covariance contraction.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- Hermitian reconstruction is genuinely Hermitian whenever the independent
diagonal coordinates are real. -/
theorem matricesFromEntries_hermitian {k N : ℕ} (z : EntryIndex k N → ℂ)
    (hz : ∀ r i, (z (r,⟨(i,i),le_rfl⟩)).im = 0) (r : Fin k) :
    (matricesFromEntries z r).conjTranspose = matricesFromEntries z r := by
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [Matrix.conjTranspose_apply,matricesFromEntries,Complex.star_def] using
      Complex.conj_eq_iff_im.mpr (hz r i)
  · by_cases hle : i ≤ j
    · have hn : ¬j ≤ i := fun h => hij (le_antisymm hle h)
      simp [Matrix.conjTranspose_apply,matricesFromEntries,hle,hn]
    · have hj : j ≤ i := le_of_not_ge hle
      simp [Matrix.conjTranspose_apply,matricesFromEntries,hle,hj]

/-- An off-diagonal label is different from every diagonal label. -/
theorem diagonal_entry_ne_offdiagonal {k N : ℕ} (a : EntryIndex k N)
    (ha : a.2.1.1 < a.2.1.2) (r : Fin k) (i : Fin N) :
    ((r,⟨(i,i),le_rfl⟩) : EntryIndex k N) ≠ a := by
  intro h
  have h₁ := congrArg (fun b : EntryIndex k N => b.2.1.1) h
  have h₂ := congrArg (fun b : EntryIndex k N => b.2.1.2) h
  change i = a.2.1.1 at h₁
  change i = a.2.1.2 at h₂
  exact (ne_of_lt ha) (h₁.symm.trans h₂)

/-- Replacing an off-diagonal entry by any complex number preserves
Hermitian symmetry of a frozen configuration with real diagonal entries. -/
theorem matricesFromEntries_replaceEntry_hermitian {k N : ℕ}
    (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2) (y : OtherEntry a → ℂ)
    (hy : ∀ r i, (replaceEntry a 0 y (r,⟨(i,i),le_rfl⟩)).im = 0)
    (x : ℂ) (r : Fin k) :
    (matricesFromEntries (replaceEntry a x y) r).conjTranspose =
      matricesFromEntries (replaceEntry a x y) r := by
  apply matricesFromEntries_hermitian
  intro s i
  have hn := diagonal_entry_ne_offdiagonal a ha s i
  simpa only [replaceEntry,dif_neg hn] using hy s i

/-- A replacement splits into its frozen zero-entry configuration and one
coordinate vector. -/
theorem replaceEntry_add_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (x : ℂ) (y : OtherEntry a → ℂ) :
    replaceEntry a x y = replaceEntry a 0 y + Pi.single a x := by
  funext j
  by_cases h : j = a <;> simp [replaceEntry,Pi.single_apply,h]

/-- Hermitian reconstruction is additive over entry configurations. -/
theorem matricesFromEntries_add {k N : ℕ} (z w : EntryIndex k N → ℂ) :
    matricesFromEntries (z+w) = matricesFromEntries z + matricesFromEntries w := by
  funext r i j
  by_cases h : i ≤ j <;> simp [matricesFromEntries,h,star_add]

/-- Hermitian reconstruction is real-linear, as needed for entry derivatives. -/
theorem matricesFromEntries_real_smul {k N : ℕ} (t : ℝ) (z : EntryIndex k N → ℂ) :
    matricesFromEntries (t • z) = t • matricesFromEntries z := by
  funext r i j
  by_cases h : i ≤ j <;> simp [matricesFromEntries,h,star_smul]

/-- The real direction of a single independent entry. -/
def entryRealDirection {k N : ℕ} (a : EntryIndex k N) :
    Fin k → Matrix (Fin N) (Fin N) ℂ := matricesFromEntries (Pi.single a 1)

/-- The imaginary direction, kept in the same dependent entry block. -/
def entryImaginaryDirection {k N : ℕ} (a : EntryIndex k N) :
    Fin k → Matrix (Fin N) (Fin N) ℂ := matricesFromEntries (Pi.single a Complex.I)

/-- Off-diagonal reconstruction has precisely the two physical supports
`(i,j)` and `(j,i)`, with conjugate coefficients. -/
theorem matricesFromEntries_single_offdiagonal {k N : ℕ} (r₀ : Fin k)
    (i j : Fin N) (hij : i < j) (x : ℂ) (r : Fin k) :
    matricesFromEntries (Pi.single (r₀, ⟨(i,j),le_of_lt hij⟩) x) r =
      if r = r₀ then Matrix.stdBasisMatrix i j x + Matrix.stdBasisMatrix j i (star x) else 0 := by
  ext p q
  by_cases hr : r = r₀
  · subst r
    by_cases hpq : p ≤ q
    · have hs : ¬ (p = j ∧ q = i) := by
        rintro ⟨rfl,rfl⟩
        exact (not_le_of_gt hij) hpq
      have hs' : ¬ (j = p ∧ i = q) := fun h => hs ⟨h.1.symm,h.2.symm⟩
      by_cases hd : p = i ∧ q = j
      · rcases hd with ⟨rfl,rfl⟩
        simp [matricesFromEntries,Pi.single_apply,Matrix.stdBasisMatrix,Matrix.of_apply,
          le_of_lt hij,ne_of_lt hij,ne_of_gt hij]
      · have hd' : ¬ (i = p ∧ j = q) := fun h => hd ⟨h.1.symm,h.2.symm⟩
        simp [matricesFromEntries,Pi.single_apply,Matrix.stdBasisMatrix,Matrix.of_apply,
          Prod.ext_iff,Subtype.ext_iff,hpq,hd,hd',hs,hs']
    · have hd : ¬ (p = i ∧ q = j) := by
        rintro ⟨rfl,rfl⟩
        exact hpq (le_of_lt hij)
      have hd' : ¬ (i = p ∧ j = q) := fun h => hd ⟨h.1.symm,h.2.symm⟩
      by_cases hs : p = j ∧ q = i
      · rcases hs with ⟨rfl,rfl⟩
        simp [matricesFromEntries,Pi.single_apply,Matrix.stdBasisMatrix,Matrix.of_apply,
          not_le_of_gt hij,ne_of_lt hij,ne_of_gt hij]
      · have hs' : ¬ (j = p ∧ i = q) := fun h => hs ⟨h.1.symm,h.2.symm⟩
        have hs'' : ¬ (q = i ∧ p = j) := fun h => hs ⟨h.2,h.1⟩
        simp [matricesFromEntries,Pi.single_apply,Matrix.stdBasisMatrix,Matrix.of_apply,
          Prod.ext_iff,Subtype.ext_iff,hpq,hd,hd',hs,hs',hs'']
  · by_cases hpq : p ≤ q <;>
      simp [matricesFromEntries,Pi.single_apply,Matrix.stdBasisMatrix,Matrix.of_apply,
        Prod.ext_iff,Subtype.ext_iff,hr,hpq]

/-- The real-coordinate direction is the symmetric matrix used by the
proved covariance contraction identities. -/
theorem entryRealDirection_offdiagonal {k N : ℕ} (r₀ : Fin k)
    (i j : Fin N) (hij : i < j) (r : Fin k) :
    entryRealDirection (r₀, ⟨(i,j),le_of_lt hij⟩) r =
      if r = r₀ then realCoordinate (1 : ℂ) i j else 0 := by
  simpa only [entryRealDirection,realCoordinate,star_one] using
    matricesFromEntries_single_offdiagonal r₀ i j hij 1 r

/-- The imaginary-coordinate direction is the Hermitian antisymmetric
matrix used by the complex covariance cancellation. -/
theorem entryImaginaryDirection_offdiagonal {k N : ℕ} (r₀ : Fin k)
    (i j : Fin N) (hij : i < j) (r : Fin k) :
    entryImaginaryDirection (r₀, ⟨(i,j),le_of_lt hij⟩) r =
      if r = r₀ then imaginaryCoordinate (1 : ℂ) i j else 0 := by
  rw [entryImaginaryDirection,matricesFromEntries_single_offdiagonal r₀ i j hij Complex.I r]
  by_cases hr : r = r₀
  · simp only [hr,ite_true,imaginaryCoordinate]
    ext p q
    simp [Matrix.stdBasisMatrix,Matrix.of_apply,Complex.star_def]
    split_ifs <;> simp
  · simp [hr]

/-- The exact two-coordinate frozen matrix perturbation. -/
theorem matricesFromEntries_replaceEntry {k N : ℕ} (a : EntryIndex k N)
    (x : ℂ) (y : OtherEntry a → ℂ) :
    matricesFromEntries (replaceEntry a x y) =
      matricesFromEntries (replaceEntry a 0 y) +
        x.re • entryRealDirection a + x.im • entryImaginaryDirection a := by
  have hx : Pi.single a x = x.re • (Pi.single a (1 : ℂ) : EntryIndex k N → ℂ) +
      x.im • (Pi.single a Complex.I : EntryIndex k N → ℂ) := by
    funext j
    by_cases h : j = a
    · simp [Pi.single_apply,h,Complex.real_smul,Complex.re_add_im]
    · simp [Pi.single_apply,h]
  rw [replaceEntry_add_single,matricesFromEntries_add,hx,matricesFromEntries_add,
    matricesFromEntries_real_smul,matricesFromEntries_real_smul]
  simp only [entryRealDirection,entryImaginaryDirection,add_assoc]

/-- The linear part of the physical pencil, evaluated on a matrix direction. -/
def Pencil.entryLinearPart {k d N : ℕ} (L : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ :=
  fun ai bj => ∑ r, L.K r ai.1 bj.1 * X r ai.2 bj.2

theorem Pencil.entryLinearPart_add {k d N : ℕ} (L : Pencil k d)
    (X Y : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    L.entryLinearPart (X+Y) = L.entryLinearPart X + L.entryLinearPart Y := by
  ext ai bj
  simp [Pencil.entryLinearPart,mul_add,Finset.sum_add_distrib]

theorem Pencil.entryLinearPart_real_smul {k d N : ℕ} (L : Pencil k d) (t : ℝ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    L.entryLinearPart (t • X) = t • L.entryLinearPart X := by
  ext ai bj
  simp [Pencil.entryLinearPart,Finset.smul_sum,mul_smul_comm,mul_left_comm,mul_assoc]

/-- Actual pencil evaluation under entry replacement is precisely an affine
pencil in the two real coordinates. This identifies the inverse in the jet
with the original ensemble generalized resolvent. -/
theorem Pencil.evaluate_replaceEntry {k d N : ℕ} (L : Pencil k d) (z : ℂ)
    (a : EntryIndex k N) (x : ℂ) (y : OtherEntry a → ℂ) :
    L.evaluate z (matricesFromEntries (replaceEntry a x y)) =
      L.evaluate z (matricesFromEntries (replaceEntry a 0 y)) -
        x.re • L.entryLinearPart (entryRealDirection a) -
        x.im • L.entryLinearPart (entryImaginaryDirection a) := by
  rw [matricesFromEntries_replaceEntry]
  ext ai bj
  simp only [Pencil.evaluate,Pencil.entryLinearPart,Pi.add_apply,Pi.smul_apply,
    Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,mul_add,mul_smul_comm,
    Finset.sum_add_distrib,Finset.smul_sum]
  abel

/-- For a realizing Hermitian pencil, every real/imaginary perturbation of
an off-diagonal entry remains invertible off the real spectral axis. -/
theorem Pencil.evaluate_replaceEntry_isUnit {k d N : ℕ} (L : Pencil k d)
    (p : NCPolynomial k) (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2) (y : OtherEntry a → ℂ)
    (hy : ∀ r i, (replaceEntry a 0 y (r,⟨(i,i),le_rfl⟩)).im = 0) (x : ℂ) :
    IsUnit (L.evaluate z (matricesFromEntries (replaceEntry a x y))) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  exact (hL N _ z (matricesFromEntries_replaceEntry_hermitian a ha y hy x) hz).1

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The frozen configurations actually produced by a Wigner input have real
diagonal coordinates, even in the complex symmetry class. -/
theorem frozen_entry_real_diagonal (N : ℕ) (a : EntryIndex k N)
    (ha : a.2.1.1 < a.2.1.2) (ω : Ω) (r : Fin k) (i : Fin N) :
    (replaceEntry a 0 (entryRest (fun j ω => W.entryTuple N ω j) a ω)
      (r,⟨(i,i),le_rfl⟩)).im = 0 := by
  have hn := diagonal_entry_ne_offdiagonal a ha r i
  have hh := congrFun (congrFun (W.hermitian N r ω) i) i
  have hi : (W.X N r ω i i).im = 0 := Complex.conj_eq_iff_im.mp hh
  simpa only [replaceEntry,dif_neg hn,entryRest,entryTuple] using hi

end WignerInput
end PolynomialWigner
