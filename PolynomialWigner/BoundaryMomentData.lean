import PolynomialWigner.ActualProjectedMomentSource
import PolynomialWigner.BoundaryAnalytic
import PolynomialWigner.ProjectedStability
import PolynomialWigner.SchurTraceFamily

/-! Actual boundary Dyson and transposed stability data for the moment family. -/
noncomputable section
open scoped BigOperators Topology
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Sign convention matching the canonical Schur trace family. -/
def boundarySign {d : ℕ} (b : BoundaryData d) (s : Bool) : InternalMatrix d :=
  if s then b.minus else b.plus

/-- Both fixed boundary matrices satisfy the precise equation used in the
actual projected source. -/
theorem regular_boundary_dyson {k d : ℕ} (P : Pencil k d) (D : DysonData P)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b) (s : Bool) :
    boundarySign b s*(P.K₀-(E : ℂ)•distinguished d-varianceMap P.K (boundarySign b s)) = 1 := by
  have hp := dyson_boundary_identity_of_tendsto D E hR.2.2
  have hm := boundary_minus_dyson P E b hp
  cases s with
  | false => exact Matrix.mul_eq_one_comm.mp hp
  | true => exact Matrix.mul_eq_one_comm.mp hm

/-- Same-sign injectivity and mixed-sign regular solvability supply every
transposed equation, with no stability-solve premise. -/
theorem regular_boundary_transposed_solvable {k d : ℕ} (P : Pencil k d) (D : DysonData P)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (s t : Bool) (B : InternalMatrix d) (hB : Matrix.trace (b.P*B)=0) :
    ∃ A : InternalMatrix d,
      A-varianceMap P.K (boundarySign b t*A*boundarySign b s)=B := by
  obtain ⟨C,hC,hplus⟩ := conditionR_boundary_stable D E hR.1 hR.2.2
  have hminus := stableWithBound_adjoint P b.plus hplus
  rw [b.plus_adjoint] at hminus
  have hinj (M : InternalMatrix d) (h : StableWithBound (P.stability M M) C) :
      Function.Injective (stabilityLinear (varianceMap P.K) M M) := by
    obtain ⟨Q,hQ,_hR,_hnorm⟩ := h
    intro U V huv
    have hh : P.stability M M U=P.stability M M V := huv
    calc
      U = Q (P.stability M M U) := (hQ U).symm
      _ = Q (P.stability M M V) := congrArg Q hh
      _ = V := hQ V
  obtain ⟨Cp,hCp,hp⟩ := transposedStability_bounded_of_injective (varianceMap P.K)
    (varianceMap_trace_symmetry P.K) b.plus b.plus (hinj b.plus hplus)
  obtain ⟨Cm,hCm,hm⟩ := transposedStability_bounded_of_injective (varianceMap P.K)
    (varianceMap_trace_symmetry P.K) b.minus b.minus (hinj b.minus hminus)
  obtain ⟨⟨Cpm,hCpm,hpm⟩,⟨Cmp,hCmp,hmp⟩⟩ := hR.2.1.transposedStability_bounded
  cases s <;> cases t
  · obtain ⟨A,hA,_⟩ := hp B; exact ⟨A,hA⟩
  · obtain ⟨A,hA,_⟩ := hpm B hB; exact ⟨A,hA⟩
  · obtain ⟨A,hA,_⟩ := hmp B hB; exact ⟨A,hA⟩
  · obtain ⟨A,hA,_⟩ := hm B; exact ⟨A,hA⟩

/-- For a finite regular family the actual transposed solutions and all
projected functionals are chosen once, before N, heights, moments or losses. -/
theorem exists_boundary_moment_family {k d : ℕ} {ι : Type*} [Fintype ι]
    (P : Pencil k d) (D : DysonData P) (E : ℝ) (b : BoundaryData d)
    (hR : RegularAt D E b) (s t : ι → Bool) (B : ι → InternalMatrix d)
    (hB : ∀ i, Matrix.trace (b.P*B i)=0) :
    ∃ A : ι → InternalMatrix d,
      (∀ i, A i-varianceMap P.K (boundarySign b (t i)*A i*boundarySign b (s i))=B i) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ i,
        ‖A i‖ ≤ C ∧ ‖boundarySign b (s i)‖ ≤ C ∧ ‖boundarySign b (t i)‖ ≤ C ∧
        ‖internalLeftTraceFunctional (A i*boundarySign b (s i))‖ ≤ C := by
  classical
  choose A hA using fun i => regular_boundary_transposed_solvable P D E b hR (s i) (t i) (B i) (hB i)
  let c := fun i => ‖A i‖+‖boundarySign b (s i)‖+‖boundarySign b (t i)‖+
    ‖internalLeftTraceFunctional (A i*boundarySign b (s i))‖
  have hc (i) : 0 ≤ c i := by dsimp [c]; positivity
  refine ⟨A,hA,1+∑ i,c i,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hc i)),?_⟩
  intro i
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hc j) (Finset.mem_univ i)
  dsimp [c] at hi ⊢
  have h₁ := norm_nonneg (A i)
  have h₂ := norm_nonneg (boundarySign b (s i))
  have h₃ := norm_nonneg (boundarySign b (t i))
  have h₄ := norm_nonneg (internalLeftTraceFunctional (A i*boundarySign b (s i)))
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end PolynomialWigner
