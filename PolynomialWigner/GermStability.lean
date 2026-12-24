import PolynomialWigner.BoundaryAnalytic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Finite

/-!
# Stability transported to local germs

For finite matrices, taking germs commutes with all ring operations. An
operator that is injective at every point of a filter is injective over the
ring of germs. This is the bridge from local analytic stability to the
algebraicity criterion for the field of meromorphic germs.
-/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PolynomialWigner
set_option maxHeartbeats 800000

section MatrixGerms
variable {α n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Entrywise passage to germs is a ring homomorphism on finite matrix paths. -/
def matrixGerm (l : Filter α) :
    (α → Matrix n n ℂ) →+* Matrix n n (Germ l ℂ) where
  toFun M := fun i j => Germ.ofFun (fun z => M z i j)
  map_zero' := by ext i j; rfl
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl
  map_add' A B := by ext i j; rfl
  map_mul' A B := by
    ext i j
    change (Germ.coeRingHom l) (fun z => ∑ a, A z i a * B z a j) =
      ∑ a, (Germ.coeRingHom l) (fun z => A z i a) * (Germ.coeRingHom l) (fun z => B z a j)
    simp only [← map_mul, ← map_sum]
    congr 1
    funext z
    simp only [Finset.sum_apply, Pi.mul_apply]

@[simp] theorem matrixGerm_apply (l : Filter α) (M : α → Matrix n n ℂ) (i j : n) :
    matrixGerm l M i j = Germ.ofFun (fun z => M z i j) := rfl

/-- Finite matrices over germs have simultaneous matrix-valued representatives. -/
theorem matrixGerm_surjective (l : Filter α) : Function.Surjective (matrixGerm (n := n) l) := by
  intro M
  have hRep : ∀ i j, ∃ f : α → ℂ, Germ.ofFun f = M i j := by
    intro i j
    exact Germ.inductionOn (M i j) (fun f => ⟨f, rfl⟩)
  choose f hf using hRep
  refine ⟨fun z i j => f i j z, ?_⟩
  ext i j
  exact hf i j

/-- Equality of matrix germs means equality of representatives on one common
filter-large set; finite dimension is essential in this assertion. -/
theorem matrixGerm_eq_iff (l : Filter α) (M N : α → Matrix n n ℂ) :
    matrixGerm l M = matrixGerm l N ↔ M =ᶠ[l] N := by
  constructor
  · intro h
    have hEntry : ∀ i j, ∀ᶠ z in l, M z i j = N z i j := by
      intro i j
      exact Germ.coe_eq.mp (congrArg (fun R : Matrix n n (Germ l ℂ) => R i j) h)
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hEntry i))] with z hz
    ext i j
    exact hz i j
  · intro h
    ext i j
    apply Germ.coe_eq.mpr
    filter_upwards [h] with z hz
    exact congrArg (fun R : Matrix n n ℂ => R i j) hz

/-- Eventual injectivity of the pointwise stability operator yields injectivity
over the ring of germs, including representatives with singularities at the base point. -/
theorem matrixGerm_stability_injective (l : Filter α) (K : ι → Matrix n n ℂ)
    (M : α → Matrix n n ℂ)
    (hStable : ∀ᶠ z in l, Function.Injective (fun R : Matrix n n ℂ =>
      R - M z * (∑ r, K r * R * K r) * M z)) :
    Function.Injective (fun R : Matrix n n (Germ l ℂ) =>
      R - matrixGerm l M * (∑ r, matrixGerm l (fun _ => K r) * R *
        matrixGerm l (fun _ => K r)) * matrixGerm l M) := by
  intro R S hRS
  obtain ⟨R₀, rfl⟩ := matrixGerm_surjective l R
  obtain ⟨S₀, rfl⟩ := matrixGerm_surjective l S
  have hForward : ∀ T : α → Matrix n n ℂ,
      matrixGerm l (fun z => T z - M z * (∑ r, K r * T z * K r) * M z) =
        matrixGerm l T - matrixGerm l M * (∑ r,
          matrixGerm l (fun _ => K r) * matrixGerm l T * matrixGerm l (fun _ => K r)) *
            matrixGerm l M := by
    intro T
    have hfun : (fun z => T z - M z * (∑ r, K r * T z * K r) * M z) =
        T - M * (∑ r, (fun _ => K r) * T * (fun _ => K r)) * M := by
      funext z
      simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
    rw [hfun]
    simp only [map_sub, map_mul, map_sum]
  dsimp only at hRS
  rw [← hForward R₀, ← hForward S₀] at hRS
  apply (matrixGerm_eq_iff l R₀ S₀).mpr
  have hEq := (matrixGerm_eq_iff l _ _).mp hRS
  filter_upwards [hStable, hEq] with z hz hEqz
  exact hz hEqz

end MatrixGerms

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Same-sign stability at one holomorphic point yields stability over its
punctured germ ring, the form needed for meromorphic algebraicity. -/
theorem dyson_germ_stability_injective {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) {z : ℂ} (hM : ContinuousAt D.M z)
    (hInjective : Function.Injective (L.stability (D.M z) (D.M z))) :
    Function.Injective (fun R : Matrix (Fin (d + 1)) (Fin (d + 1)) (Germ (𝓝[≠] z) ℂ) =>
      R - matrixGerm (𝓝[≠] z) D.M * (∑ r,
        matrixGerm (𝓝[≠] z) (fun _ => L.K r) * R *
          matrixGerm (𝓝[≠] z) (fun _ => L.K r)) * matrixGerm (𝓝[≠] z) D.M) := by
  apply matrixGerm_stability_injective
  exact (stability_injective_near D hM hInjective).filter_mono nhdsWithin_le_nhds

end PolynomialWigner
