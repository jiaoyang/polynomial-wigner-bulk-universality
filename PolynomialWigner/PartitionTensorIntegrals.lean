import PolynomialWigner.CompactFactorialLabels
import PolynomialWigner.FactorialPartitions

/-! The block-diagonal tests in the literal partition formula (4.58), with
actual tensor-product integrals against a counting measure with multiplicities. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory
namespace PolynomialWigner
namespace FactorialPartition
variable {q : ℕ} (p : FactorialPartition q)

/-- Duplicate each block coordinate at all labels belonging to that block. -/
def diagonal (y : p.Roots→ℝ) : Fin q→ℝ :=
  fun j=>y ⟨p.root j,p.root_root j⟩

/-- Restrict a tuple to the canonical representative of each block. -/
def project (x : Fin q→ℝ) : p.Roots→ℝ := fun r=>x r.val

@[simp] theorem project_diagonal (y : p.Roots→ℝ) : p.project (p.diagonal y)=y := by
  funext r
  simp only [project,diagonal]
  congr 1
  exact Subtype.ext r.property

 theorem root_assignment_surjective :
    Function.Surjective (fun j=> (⟨p.root j,p.root_root j⟩ : p.Roots)) := by
  intro r
  exact ⟨r.val,Subtype.ext r.property⟩

 theorem continuous_diagonal : Continuous p.diagonal :=
  continuous_pi (fun j=>continuous_apply _)

 theorem continuous_project : Continuous p.project :=
  continuous_pi (fun r=>continuous_apply _)

 theorem diagonal_hasCompactSupport {V : Type*} [Zero V] (φ : (Fin q→ℝ)→V)
    (hφ : HasCompactSupport φ) : HasCompactSupport (fun y=>φ (p.diagonal y)) := by
  apply (hφ.image p.continuous_project).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal
  · intro y hy
    exact ⟨p.diagonal y,subset_tsupport φ hy,p.project_diagonal y⟩
  · exact (hφ.image p.continuous_project).isClosed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The actual product-measure integral of the block-diagonal test. -/
def tensorIntegral (ξ : LocalCountingMeasure) (φ : (Fin q→ℝ)→V) : V :=
  ∫y : p.Roots→ℝ,φ (p.diagonal y) ∂Measure.pi (fun _ : p.Roots=>ξ.measure)

 theorem tensorIntegral_eq_labels {ξ : LocalCountingMeasure} {K : Set ℝ}
    (l : CompactParticleList ξ K) (hK : IsCompact K)
    (φ : (Fin q→ℝ)→V) (hφ : ∀y,(¬∀j,y j∈K)→φ y=0) :
    p.tensorIntegral ξ φ=
      ∑a : p.Roots→Fin l.count,φ (fun j=>l.position (a ⟨p.root j,p.root_root j⟩)) := by
  classical
  exact l.diagonal_integral_eq_sum hK _ p.root_assignment_surjective φ hφ

 theorem integrable_diagonal {ξ : LocalCountingMeasure} (φ : (Fin q→ℝ)→V)
    (hφ : HasCompactSupport φ) :
    Integrable (fun y : p.Roots→ℝ=>φ (p.diagonal y))
      (Measure.pi (fun _ : p.Roots=>ξ.measure)) := by
  classical
  exact (ξ.compactParticleList (factorialSupport_isCompact φ hφ)).diagonal_integrable
    (factorialSupport_isCompact φ hφ) _ p.root_assignment_surjective φ (factorialSupport_support φ)

end FactorialPartition
end PolynomialWigner
