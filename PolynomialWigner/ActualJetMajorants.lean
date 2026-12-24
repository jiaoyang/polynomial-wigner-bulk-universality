import PolynomialWigner.HighMomentJetBounds
import PolynomialWigner.ActualCoordinateCovariance
import PolynomialWigner.HermitianEntryJets

/-! Concrete observable and support bounds for actual pencil jets. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- The full matrix lifting an internal observable has exactly one nonzero
internal block per physical site. -/
theorem internal_lift_entry_norm_sum {m : Type*} [Fintype m] [DecidableEq m]
    (N : ℕ) (B : Matrix m m ℂ) :
    (∑ ai : m × Fin N, ∑ bj : m × Fin N,
      ‖physicalBlocks.symm (physicalLift B) ai bj‖) =
        (N : ℝ)*(∑ a, ∑ b, ‖B a b‖) := by
  have he (a b : m) (i j : Fin N) :
      physicalBlocks.symm (physicalLift B) (a,i) (b,j) = if i=j then B a b else 0 := by
    change (physicalLift B i j) a b = _
    by_cases h : i=j <;> simp [physicalLift,Matrix.diagonal_apply,h]
  simp only [Fintype.sum_prod_type,he]
  simp only [apply_ite norm,norm_zero]
  simp [Finset.mul_sum]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The actual projected normalized trace has a dimension-independent entry
bound whose constant is an explicit internal matrix entry norm sum. -/
theorem projectedPhysicalTrace_entry_bound {m : Type*} [Fintype m] [DecidableEq m]
    (N : ℕ) (hN : 0 < N) (B : Matrix m m ℂ)
    (T : Matrix (m × Fin N) (m × Fin N) ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hT : ∀ i j, ‖T i j‖ ≤ A) :
    ‖projectedPhysicalTrace (N : ℂ)⁻¹ B T‖ ≤ (∑ a, ∑ b, ‖B a b‖)*A := by
  rw [projectedPhysicalTrace_eq_full_trace,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left
    (norm_trace_pairing_le _ T ((N : ℝ)*(∑ a, ∑ b, ‖B a b‖)) A
      (internal_lift_entry_norm_sum N B).le hA hT) (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans_eq
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  field_simp
  ring

/-- The scalar support of an off-diagonal physical entry contains only the
two physical sites, with all internal coordinates. -/
def actualEntrySupport {k d N : ℕ} (a : EntryIndex k N) : Finset (Fin (d+1) × Fin N) :=
  Finset.univ.product {a.2.1.1,a.2.1.2}

theorem actualEntrySupport_card_le {k d N : ℕ} (a : EntryIndex k N) :
    (actualEntrySupport (d := d) a).card ≤ 2*(d+1) := by
  unfold actualEntrySupport
  rw [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  have hpair : ({a.2.1.1,a.2.1.2} : Finset (Fin N)).card ≤ 2 := by
    exact Finset.card_le_two
  nlinarith

namespace Pencil
variable {k d N : ℕ} (L : Pencil k d)

/-- The two actual entry directions in the scalar matrix coordinates. -/
def actualEntryDirections (a : EntryIndex k N) (b : Bool) :
    Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ :=
  if b then L.entryLinearPart (entryImaginaryDirection a)
    else L.entryLinearPart (entryRealDirection a)

/-- Both coordinate directions are supported on the same fixed two-site
subspace; there is no independence assumption inside that subspace. -/
theorem actualEntryDirections_supported (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2)
    (b : Bool) (i j : Fin (d+1) × Fin N)
    (hout : i ∉ actualEntrySupport (d := d) a ∨ j ∉ actualEntrySupport (d := d) a) :
    L.actualEntryDirections a b i j = 0 := by
  rcases a with ⟨r,⟨⟨u,v⟩,huv⟩⟩
  have hr := L.physicalBlocks_entryRealDirection r u v ha
  have hi := L.physicalBlocks_entryImaginaryDirection r u v ha
  have hre := congrArg (fun T => T i.2 j.2 i.1 j.1) hr
  have hie := congrArg (fun T => T i.2 j.2 i.1 j.1) hi
  simp only [physicalBlocks_apply] at hre hie
  simp only [actualEntrySupport,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton,not_or] at hout
  cases b
  · change L.entryLinearPart (entryRealDirection _) i j = 0
    rw [hre]
    rcases hout with h | h
    · simp [realCoordinate,Matrix.stdBasisMatrix,h.1,h.2,Ne.symm h.1,Ne.symm h.2]
    · simp [realCoordinate,Matrix.stdBasisMatrix,h.1,h.2,Ne.symm h.1,Ne.symm h.2]
  · change L.entryLinearPart (entryImaginaryDirection _) i j = 0
    rw [hie]
    rcases hout with h | h
    · simp [imaginaryCoordinate,Matrix.stdBasisMatrix,h.1,h.2,Ne.symm h.1,Ne.symm h.2]
    · simp [imaginaryCoordinate,Matrix.stdBasisMatrix,h.1,h.2,Ne.symm h.1,Ne.symm h.2]

/-- A dimension-independent scalar entry bound for the two directions. -/
theorem actualEntryDirections_entry_le (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2)
    (b : Bool) (i j : Fin (d+1) × Fin N) :
    ‖L.actualEntryDirections a b i j‖ ≤ 2*‖L.K a.1 i.1 j.1‖ := by
  rcases a with ⟨r,⟨⟨u,v⟩,huv⟩⟩
  have hstd (u v : Fin N) :
      ‖Matrix.stdBasisMatrix u v (L.K r) i.2 j.2 i.1 j.1‖ ≤ ‖L.K r i.1 j.1‖ := by
    by_cases h : u=i.2 ∧ v=j.2 <;> simp [Matrix.stdBasisMatrix,h]
  cases b
  · have hr := congrArg (fun T => T i.2 j.2 i.1 j.1)
      (L.physicalBlocks_entryRealDirection r u v ha)
    simp only [physicalBlocks_apply] at hr
    change ‖L.entryLinearPart (entryRealDirection _) i j‖ ≤ _
    rw [hr]
    apply (norm_add_le _ _).trans
    exact (add_le_add (hstd u v) (hstd v u)).trans_eq (by ring)
  · have hr := congrArg (fun T => T i.2 j.2 i.1 j.1)
      (L.physicalBlocks_entryImaginaryDirection r u v ha)
    simp only [physicalBlocks_apply] at hr
    change ‖L.entryLinearPart (entryImaginaryDirection _) i j‖ ≤ _
    rw [hr]
    change ‖Complex.I*(Matrix.stdBasisMatrix u v (L.K r) i.2 j.2 i.1 j.1 -
      Matrix.stdBasisMatrix v u (L.K r) i.2 j.2 i.1 j.1)‖ ≤ _
    rw [norm_mul,Complex.norm_I,one_mul]
    exact (norm_sub_le _ _).trans ((add_le_add (hstd u v) (hstd v u)).trans_eq (by ring))

/-- The global Hermitian entry directions, including real diagonal entries. -/
def actualHermitianDirections (a : EntryIndex k N) (b : Bool) :
    Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ :=
  if b then L.entryLinearPart (hermitianImaginaryDirection a)
    else L.entryLinearPart (hermitianRealDirection a)

theorem physicalBlocks_actualHermitianDirections (a : EntryIndex k N) (b : Bool) :
    physicalBlocks (L.actualHermitianDirections a b) = physicalEntryDirection L.K a b := by
  cases b
  · exact L.physicalBlocks_hermitianRealDirection a
  · exact L.physicalBlocks_hermitianImaginaryDirection a

/-- Fixed two-site support for the actual globally Hermitian directions. -/
theorem actualHermitianDirections_supported (a : EntryIndex k N) (b : Bool)
    (i j : Fin (d+1) × Fin N)
    (hout : i ∉ actualEntrySupport (d := d) a ∨ j ∉ actualEntrySupport (d := d) a) :
    L.actualHermitianDirections a b i j = 0 := by
  have he := congrArg (fun T => T i.2 j.2 i.1 j.1)
    (L.physicalBlocks_actualHermitianDirections a b)
  simp only [physicalBlocks_apply] at he
  rw [he]
  simp only [actualEntrySupport,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton,not_or] at hout
  rcases hout with h | h
  · cases b <;> by_cases ha : a.2.1.1 = a.2.1.2 <;>
      simp [ha,physicalEntryDirection,realCoordinate,imaginaryCoordinate,Matrix.stdBasisMatrix,
        h.1,h.2,Ne.symm h.1,Ne.symm h.2]
  · cases b <;> by_cases ha : a.2.1.1 = a.2.1.2 <;>
      simp [ha,physicalEntryDirection,realCoordinate,imaginaryCoordinate,Matrix.stdBasisMatrix,
        h.1,h.2,Ne.symm h.1,Ne.symm h.2]

/-- Uniform scalar entry bounds for both directions, with no restriction on
whether the distinguished entry is diagonal. -/
theorem actualHermitianDirections_entry_le (a : EntryIndex k N) (b : Bool)
    (i j : Fin (d+1) × Fin N) :
    ‖L.actualHermitianDirections a b i j‖ ≤ 2*‖L.K a.1 i.1 j.1‖ := by
  by_cases ha : a.2.1.1 = a.2.1.2
  · have he := congrArg (fun T => T i.2 j.2 i.1 j.1)
      (L.physicalBlocks_actualHermitianDirections a b)
    simp only [physicalBlocks_apply] at he
    rw [he]
    cases b
    · simp only [physicalEntryDirection,ha,if_true,Bool.false_eq_true,if_false]
      have hstd (u v : Fin N) :
          ‖Matrix.stdBasisMatrix u v (L.K a.1) i.2 j.2 i.1 j.1‖ ≤ ‖L.K a.1 i.1 j.1‖ := by
        by_cases h : u=i.2 ∧ v=j.2 <;> simp [Matrix.stdBasisMatrix,h]
      exact (hstd _ _).trans (by linarith [norm_nonneg (L.K a.1 i.1 j.1)])
    · simp [physicalEntryDirection,ha]
  · have he : L.actualHermitianDirections a b = L.actualEntryDirections a b := by
      cases b <;> simp [actualHermitianDirections,actualEntryDirections,
        hermitianRealDirection_eq,hermitianImaginaryDirection_eq,ha]
    rw [he]
    exact L.actualEntryDirections_entry_le a (lt_of_le_of_ne a.2.2 ha) b i j

end Pencil

end PolynomialWigner
