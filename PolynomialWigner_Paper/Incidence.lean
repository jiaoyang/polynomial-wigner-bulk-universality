import PolynomialWigner_Paper.Determinants
import PolynomialWigner_Paper.Absolute

/-! Coordinates for the incidence equation in the proof of 3.11(b). -/
noncomputable section
namespace PolynomialWigner.Paper45.Incidence
open scoped Matrix
open Matrix
set_option maxHeartbeats 1200000
variable {k d n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

abbrev Mat (d n : ℕ) (R : Type*) := Matrix (Fin d) (Fin n) R
abbrev Data (k n : ℕ) (R : Type*) := Matrix (Fin k × Fin n) (Fin n) R
abbrev Ind (d n : ℕ) := Fin d × Fin n

def stack (X : Fin k → Mat n n R) : Data k n R := fun i b => X i.1 b i.2
def unstack (H : Data k n R) : Fin k → Mat n n R := fun r a b => H (r,b) a
def col (Y : Mat d n R) : Ind d n → R := fun i => Y i.1 i.2
def unpack (v : Ind d n → R) : Mat d n R := fun i j => v (i,j)

def action (A : Fin k → Mat d d R) (Y : Mat d n R) :
    Matrix (Fin d) (Fin k × Fin n) R := fun a i => (A i.1 * Y) a i.2

def pencil (A : Fin k → Mat d d R) (H : Data k n R) : Matrix (Ind d n) (Ind d n) R :=
  1 - of fun i j => ∑ r, A r i.1 j.1 * H (r,j.2) i.2

theorem kernelEquation (A : Fin k → Mat d d R) (H : Data k n R) (Y : Mat d n R) :
    pencil A H *ᵥ col Y = col (Y - action A Y * H) := by
  rw [pencil,sub_mulVec,one_mulVec]
  funext ⟨i,a⟩
  simp only [Pi.sub_apply,col,sub_apply,mul_apply,action,Matrix.mulVec,dotProduct,
    of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  exact mul_right_comm _ _ _

theorem incidence_iff (A : Fin k → Mat d d R) (H : Data k n R) (Y : Mat d n R) :
    pencil A H *ᵥ col Y = 0 ↔ Y = action A Y * H := by
  rw [kernelEquation]
  constructor
  · intro h
    exact sub_eq_zero.mp (Matrix.ext fun i j => congrFun h (i,j))
  · intro h
    rw [sub_eq_zero.mpr h]; rfl

theorem mapAction (φ : R →+* S) (A : Fin k → Mat d d R) (Y : Mat d n R) :
    (action A Y).map φ = action (fun r => (A r).map φ) (Y.map φ) := by
  ext i ⟨r,j⟩
  exact congrArg (fun M : Mat d n S => M i j) (Matrix.map_mul (L := A r) (M := Y) (f := φ))

theorem mapPencil (φ : R →+* S) (A : Fin k → Mat d d R) (H : Data k n R) :
    (pencil A H).map φ = pencil (fun r => (A r).map φ) (H.map φ) := by
  ext i j
  simp [pencil,Matrix.one_apply,apply_ite,map_sum]

def extend [Algebra ℂ R] (A : Fin k → Mat d d ℂ) : Fin k → Mat d d R :=
  fun r => (A r).map (algebraMap ℂ R)

theorem pencilDet [Algebra ℂ R] (A : Fin k → Mat d d ℂ) (X : Fin k → Mat n n R) :
    (pencil (extend A) (stack X)).det = monicDet A X := by
  unfold monicDet flatDet
  congr 1
  rw [map_sub,map_one,map_sum]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [pencil,extend,stack,Matrix.sum_apply,Algebra.smul_def]

def evalTuple [Algebra ℂ R] (H : Data k n R) : EntryRing k n →ₐ[ℂ] R :=
  MvPolynomial.aeval fun x => H (x.1,x.2.2) x.2.1

theorem mapGenericPencil [Algebra ℂ R] (A : Fin k → Mat d d ℂ) (H : Data k n R) :
    (evalTuple H).toRingHom.mapMatrix (pencil (extend A) (stack (genericTuple k n))) =
      pencil (extend A) H := by
  change (pencil _ _).map (evalTuple H).toRingHom = _
  rw [mapPencil]
  have ht : (stack (genericTuple k n)).map (evalTuple H).toRingHom = H := by
    ext ⟨r,j⟩ i
    exact MvPolynomial.aeval_X _ (r,i,j)
  rw [ht]
  have hc : (fun r => (extend A r : Mat d d (EntryRing k n)).map (evalTuple H).toRingHom) =
      (extend A : Fin k → Mat d d R) := by
    funext r
    ext i j
    exact (evalTuple H).commutes (A r i j)
  rw [hc]

theorem evalMonicDet [Algebra ℂ R] (A : Fin k → Mat d d ℂ) (H : Data k n R) :
    evalTuple H (monicDet A (genericTuple k n)) = (pencil (extend A) H).det := by
  rw [← pencilDet]
  exact (RingHom.map_det (evalTuple H).toRingHom _).trans (congrArg Matrix.det (mapGenericPencil A H))

#print axioms evalMonicDet
end PolynomialWigner.Paper45.Incidence
