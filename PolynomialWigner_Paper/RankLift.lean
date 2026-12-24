import PolynomialWigner_Paper.IncidenceRank
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Clearing denominators separately in each factor of a rank factorization. -/
noncomputable section
namespace PolynomialWigner.Paper45.Incidence
open scoped Matrix nonZeroDivisors
open Matrix Module
set_option maxHeartbeats 1600000
variable {d n k : ℕ} {K R : Type*} [Field K] [CommRing R]

theorem rankFactorization (Y : Mat d n K) :
    ∃ (r : ℕ) (U : Mat d r K) (V : Mat r n K), U * V = Y ∧ r = finrank K (space Y) := by
  let D := Module.finBasis K (space Y)
  let z : Fin n → space Y := fun j => ⟨Y.col j, Pi.single j 1, Matrix.mulVec_single_one Y j⟩
  let U : Mat d (finrank K (space Y)) K := fun i a => (D a).val i
  let V : Mat (finrank K (space Y)) n K := fun a j => D.equivFun (z j) a
  refine ⟨_, U,V,?_,rfl⟩
  ext i j
  have he := congrArg (space Y).subtype (D.sum_equivFun (z j))
  rw [map_sum] at he
  have hx := congrFun he i
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at hx
  rw [Matrix.mul_apply]
  exact (Finset.sum_congr rfl (fun a _ => mul_comm (U i a) (V a j))).trans hx

theorem space_smul (Y : Mat d n K) (a : K) (ha : a ≠ 0) :
    space (a • Y) = space Y := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨a • v, by simp only [mulVecLin_apply,Matrix.mulVec_smul,Matrix.smul_mulVec_assoc]⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨a⁻¹ • v, by simp only [mulVecLin_apply,Matrix.mulVec_smul,Matrix.smul_mulVec_assoc,
      inv_smul_smul₀ ha]⟩

def Clears (f : R →+* K) : Prop :=
  ∀ (ι : Type) [Finite ι] (v : ι → K), ∃ a : R, f a ≠ 0 ∧ ∀ i, ∃ y, f y = f a * v i

theorem quotientClears (I : Ideal R) [I.IsPrime] [Algebra (R ⧸ I) K] [IsFractionRing (R ⧸ I) K] :
    Clears ((algebraMap (R ⧸ I) K).comp (Ideal.Quotient.mk I)) := by
  intro ι _ v
  obtain ⟨u,hu⟩ := IsLocalization.exist_integer_multiples_of_finite (R ⧸ I)⁰ v
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (u.val)
  refine ⟨a,?_,?_⟩
  · rw [RingHom.comp_apply,ha]
    exact (IsLocalization.map_units K u).ne_zero
  intro i
  obtain ⟨z,hz⟩ := hu i
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y,?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, ha,hy,hz,Algebra.smul_def]

theorem liftMatrix {ι κ : Type} [Finite ι] [Finite κ] (f : R →+* K) (hc : Clears f)
    (M : Matrix ι κ K) : ∃ a : R, f a ≠ 0 ∧ ∃ U : Matrix ι κ R, U.map f = f a • M := by
  obtain ⟨a,ha,h⟩ := hc (ι × κ) (fun ij => M ij.1 ij.2)
  choose u hu using h
  exact ⟨a,ha, fun i j => u (i,j),Matrix.ext fun i j => hu (i,j)⟩

theorem liftKernel (f : R →+* K) (hc : Clears f) (M : Matrix (Ind d n) (Ind d n) R)
    (hz : (M.map f).det = 0) :
    ∃ (r : ℕ) (U : Mat d r R) (V : Mat r n R), U.map f * V.map f ≠ 0 ∧
      M.map f *ᵥ col (U.map f * V.map f) = 0 ∧
      r = finrank K (space (U.map f * V.map f)) := by
  obtain ⟨y,hy,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hne : unpack y ≠ 0 := fun h => hy (congrArg col h)
  obtain ⟨r,B,C,hbc,hr⟩ := rankFactorization (unpack y)
  obtain ⟨a,ha,U,hu⟩ := liftMatrix f hc B
  obtain ⟨b,hb,V,hv⟩ := liftMatrix f hc C
  refine ⟨r,U,V,?_⟩
  rw [hu,hv, Matrix.smul_mul,Matrix.mul_smul,smul_smul,hbc,space_smul _ _ (mul_ne_zero ha hb)]
  refine ⟨smul_ne_zero (mul_ne_zero ha hb) hne,?_,hr⟩
  change M.map f *ᵥ ((f a * f b) • y) = 0
  rw [Matrix.mulVec_smul,he,smul_zero]

#print axioms liftKernel
end PolynomialWigner.Paper45.Incidence
