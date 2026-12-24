import PolynomialWigner.PhysicalBlocks
import PolynomialWigner.ActualCoordinateCovariance

/-! Exact reconstruction of the random pencil as a sum of scalar independent
entry coordinates times their physical block directions. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- Recombine the two real coordinates of a complex off-diagonal entry. -/
theorem physical_coordinate_recombine {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [Algebra ℂ R] (K : R) (i j : n) (z : ℂ) :
    (z.re : ℂ) • realCoordinate K i j + (z.im : ℂ) • imaginaryCoordinate K i j =
      Matrix.stdBasisMatrix i j (z • K) + Matrix.stdBasisMatrix j i (star z • K) := by
  have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have hc : (z.re : ℂ) - (z.im : ℂ) * Complex.I = star z := by
    apply Complex.ext <;> simp [Complex.star_def]
  calc
    _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • Matrix.stdBasisMatrix i j K +
        ((z.re : ℂ) - (z.im : ℂ) * Complex.I) • Matrix.stdBasisMatrix j i K := by
      unfold realCoordinate imaginaryCoordinate
      module
    _ = _ := by rw [hz,hc,Matrix.smul_stdBasisMatrix,Matrix.smul_stdBasisMatrix]

/-- Summing a Hermitian upper triangle gives the entire physical block
matrix, including its actual diagonal entries. -/
theorem upper_triangle_block_reconstruction {n R : Type*} [Fintype n] [LinearOrder n] [DecidableEq n]
    [Ring R] [Algebra ℂ R] (K : R) (X : Matrix n n ℂ) (hX : X.conjTranspose = X) :
    (∑ i, ∑ j, if i < j then
      Matrix.stdBasisMatrix i j (X i j • K) + Matrix.stdBasisMatrix j i (star (X i j) • K)
      else 0) + (∑ i, Matrix.stdBasisMatrix i i (X i i • K)) =
      Matrix.of (fun i j => X i j • K) := by
  ext p q
  simp only [Matrix.add_apply,Matrix.sum_apply]
  have heq (i j : n) :
      (if i < j then Matrix.stdBasisMatrix i j (X i j • K) +
        Matrix.stdBasisMatrix j i (star (X i j) • K) else 0) p q =
      (if i < j then (if i=p ∧ j=q then X i j • K else 0) +
        (if j=p ∧ i=q then star (X i j) • K else 0) else 0) := by
    by_cases hij : i < j <;> simp [hij,Matrix.stdBasisMatrix,Matrix.of_apply]
  simp only [heq]
  have hsplit (i j : n) :
      (if i < j then (if i=p ∧ j=q then X i j • K else 0) +
        (if j=p ∧ i=q then star (X i j) • K else 0) else 0) =
      (if i < j then (if i=p ∧ j=q then X i j • K else 0) else 0) +
        (if i < j then (if j=p ∧ i=q then star (X i j) • K else 0) else 0) := by
    by_cases hij : i < j <;> simp [hij]
  have hd (i j : n) :
      (if i < j then (if i=p ∧ j=q then X i j • K else 0) else 0) =
      (if i=p ∧ j=q then (if p<q then X p q • K else 0) else 0) := by
    by_cases he : i=p ∧ j=q
    · rcases he with ⟨rfl,rfl⟩
      simp
    · by_cases hij : i < j <;> simp [he,hij]
  have hr (i j : n) :
      (if i < j then (if j=p ∧ i=q then star (X i j) • K else 0) else 0) =
      (if j=p ∧ i=q then (if q<p then star (X q p) • K else 0) else 0) := by
    by_cases he : j=p ∧ i=q
    · rcases he with ⟨rfl,rfl⟩
      simp
    · by_cases hij : i < j <;> simp [he,hij]
  simp_rw [hsplit,hd,hr,Finset.sum_add_distrib]
  have hh : star (X q p) = X p q := congrFun (congrFun hX p) q
  rcases lt_trichotomy p q with h | h | h
  · simp [Matrix.stdBasisMatrix,Matrix.of_apply,ite_and,h,not_lt_of_ge h.le,hh,ne_of_lt h]
  · subst q
    simp [Matrix.stdBasisMatrix,Matrix.of_apply,ite_and]
  · simp [Matrix.stdBasisMatrix,Matrix.of_apply,ite_and,h,not_lt_of_ge h.le,hh,ne_of_gt h]

/-- A fixed input label contributes its actual Hermitian matrix through the
upper-entry and real/imaginary coordinate indexing. -/
theorem physical_input_coordinate_expansion {k N : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    (K : Fin k → R) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (r : Fin k) :
    (∑ a : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, ∑ b : Bool,
      (entryCoordinate b (X r a.1.1 a.1.2) : ℂ) •
        physicalEntryDirection K (r,a) b) = Matrix.of (fun i j => X r i j • K r) := by
  have hp (a : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      (∑ b : Bool, (entryCoordinate b (X r a.1.1 a.1.2) : ℂ) •
        physicalEntryDirection K (r,a) b) =
      if a.1.1 = a.1.2 then Matrix.stdBasisMatrix a.1.1 a.1.1 (X r a.1.1 a.1.1 • K r)
      else Matrix.stdBasisMatrix a.1.1 a.1.2 (X r a.1.1 a.1.2 • K r) +
        Matrix.stdBasisMatrix a.1.2 a.1.1 (star (X r a.1.1 a.1.2) • K r) := by
    rcases a with ⟨⟨i,j⟩,hij⟩
    by_cases he : i = j
    · subst j
      have hh : star (X r i i) = X r i i := congrFun (congrFun (hX r) i) i
      have hr : ((X r i i).re : ℂ) = X r i i := Complex.conj_eq_iff_re.mp hh
      simp [physicalEntryDirection,entryCoordinate,Fintype.sum_bool,hr,Matrix.smul_stdBasisMatrix]
      change Matrix.stdBasisMatrix i i (((X r i i).re : ℂ) • K r) = _
      rw [hr]
    · simpa [physicalEntryDirection,entryCoordinate,Fintype.sum_bool,he,add_comm] using
        physical_coordinate_recombine (K r) i j (X r i j)
  simp_rw [hp]
  exact (sum_upper_triangular
    (fun i j => Matrix.stdBasisMatrix i j (X r i j • K r) +
      Matrix.stdBasisMatrix j i (star (X r i j) • K r))
    (fun i => Matrix.stdBasisMatrix i i (X r i i • K r))).trans
      (upper_triangle_block_reconstruction (K r) (X r) (hX r))

/-- The actual random pencil term is a sum of the independent scalar entry
coordinates multiplied by the same directions used in the cumulant expansion. -/
theorem Pencil.physicalRandomPart_coordinate_expansion {k d N : ℕ} (L : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose = X r) :
    L.physicalRandomPart X =
      ∑ v : EntryIndex k N × Bool,
        (entryCoordinate v.2 (X v.1.1 v.1.2.1.1 v.1.2.1.2) : ℂ) •
          physicalEntryDirection L.K v.1 v.2 := by
  simp only [Fintype.sum_prod_type]
  simp_rw [physical_input_coordinate_expansion L.K X hX]
  ext i j a b
  simp [Pencil.physicalRandomPart,Matrix.sum_apply,Matrix.smul_apply]

end PolynomialWigner
