import PolynomialWigner.BoundaryMomentData
import PolynomialWigner.ActualMomentMajorant

/-! Fixed finite deterministic constants for the actual cumulant event. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

@[simp] theorem normalized_internalLeftTrace_eq {d N : ℕ} (D : InternalMatrix d) :
    normalizedPhysicalTraceFunctional (n := Fin N) N (internalLeftTraceFunctional D) =
      physicalProjectedTraceLinearMap D := by
  ext U
  simp only [normalizedPhysicalTraceFunctional_apply,internalLeftTraceFunctional_apply,
    physicalProjectedTraceLinearMap,LinearMap.comp_apply,LinearMap.smul_apply,
    Matrix.traceLinearMap_apply,LinearMap.mulLeft_apply,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]

/-- All deterministic majorant constants can be chosen before N, spectral
height, truncation order, or moment order for a fixed finite test family. -/
theorem exists_fixed_moment_constants {k d : ℕ} {ι : Type*} [Fintype ι]
    (P : Pencil k d) (Ba Bb A Ms : ι → InternalMatrix d) :
    ∃ K CB P₀ : ℝ, 0 ≤ K ∧ 0 ≤ CB ∧ 0 ≤ P₀ ∧
      (∀ r, ‖P.K r‖ ≤ K) ∧ (∀ r i j, ‖P.K r i j‖ ≤ K) ∧
      (∀ i, (∑ a, ∑ b, ‖Ba i a b‖) ≤ CB) ∧
      (∀ i, (∑ a, ∑ b, ‖Bb i a b‖) ≤ P₀) ∧
      ∀ N, 0 < N → ∀ i, ∀ v : EntryIndex k N × Bool, ∀ U H,
        0 ≤ H → (∀ a b, ‖U a b‖ ≤ H) →
        ‖physicalWordFunctional (normalizedPhysicalTraceFunctional N (internalLeftTraceFunctional (A i*Ms i)))
          (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*H := by
  classical
  let K := 1+∑ r, ‖P.K r‖
  let CBa := fun i => ∑ a, ∑ b, ‖Ba i a b‖
  let CBb := fun i => ∑ a, ∑ b, ‖Bb i a b‖
  let Cφ := fun i => (∑ a, ∑ b, ‖(A i*Ms i) a b‖)*(((2*(d+1) : ℕ) : ℝ)^2*(2*K))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBa (i) : 0 ≤ CBa i := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hBb (i) : 0 ≤ CBb i := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hφ (i) : 0 ≤ Cφ i := by dsimp [Cφ]; positivity
  have hKn (r) : ‖P.K r‖ ≤ K := by
    have h := Finset.single_le_sum (fun r (_ : r ∈ Finset.univ) => norm_nonneg (P.K r)) (Finset.mem_univ r)
    dsimp [K]
    linarith
  have hKe (r i j) : ‖P.K r i j‖ ≤ K := (matrix_entry_le_opNorm (P.K r) i j).trans (hKn r)
  refine ⟨K,∑ i,CBa i,∑ i,(CBb i+Cφ i),hK,
    Finset.sum_nonneg (fun i _ => hBa i),Finset.sum_nonneg (fun i _ => add_nonneg (hBb i) (hφ i)),
    hKn,hKe,?_,?_,?_⟩
  · intro i
    exact Finset.single_le_sum (fun j _ => hBa j) (Finset.mem_univ i)
  · intro i
    exact (le_add_of_nonneg_right (hφ i)).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (hBb j) (hφ j)) (Finset.mem_univ i))
  · intro N hN i v U H hH hU
    rw [normalized_internalLeftTrace_eq]
    apply (physicalWordFunctional_projected_bound P (A i*Ms i) v K hK hN hKe U H hH hU).trans
    apply mul_le_mul_of_nonneg_right _ hH
    exact (le_add_of_nonneg_left (hBb i)).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (hBb j) (hφ j)) (Finset.mem_univ i))

end PolynomialWigner
