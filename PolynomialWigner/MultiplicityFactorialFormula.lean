import PolynomialWigner.PartitionTensorIntegrals
import PolynomialWigner.FactorialPartitionFormula

/-! The literal formula (4.58) for arbitrary locally finite counting measures,
including integer multiplicities, and arbitrary compactly supported real or
complex tests. The factorial side is defined independently by distinct labels
of an actual compact particle list; the partition formula proves its cutoff
and enumeration independence. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory
namespace PolynomialWigner
variable {𝕜 : Type*} [RCLike 𝕜]

 theorem CompactParticleList.factorialIntegral_partition
    {ξ : LocalCountingMeasure} {K : Set ℝ} (l : CompactParticleList ξ K)
    (hK : IsCompact K) {q : ℕ} (φ : (Fin q→ℝ)→𝕜)
    (hφ : ∀y,(¬∀j,y j∈K)→φ y=0) :
    l.factorialIntegral φ=∑p : FactorialPartition q,(p.coefficient:𝕜)*p.tensorIntegral ξ φ := by
  classical
  have hf := FactorialPartition.sum_injective_eq_partition_sum (q:=q) (α:=Fin l.count)
    (fun t=>φ (fun j=>l.position (t j)))
  have hd : (fun a b : Fin l.count=>Classical.propDecidable (a=b))=
      instDecidableEqFin l.count := Subsingleton.elim _ _
  rw [hd] at hf
  have hf' : l.factorialIntegral φ=∑p : FactorialPartition q,(p.coefficient:𝕜)*
      ∑a : p.Roots→Fin l.count,φ (fun j=>l.position (a ⟨p.root j,p.root_root j⟩)) := by
    simpa only [CompactParticleList.factorialIntegral] using hf
  rw [hf']
  apply Finset.sum_congr rfl
  intro p _
  rw [p.tensorIntegral_eq_labels l hK φ hφ]

/-- Formula (4.58) before expanding the signed-factorial block coefficient. -/
theorem multiplicityFactorialIntegral_partition (ξ : LocalCountingMeasure) {q : ℕ}
    (φ : (Fin q→ℝ)→𝕜) (hφ : HasCompactSupport φ) :
    multiplicityFactorialIntegral ξ φ hφ=
      ∑p : FactorialPartition q,(p.coefficient:𝕜)*p.tensorIntegral ξ φ :=
  (ξ.compactParticleList (factorialSupport_isCompact φ hφ)).factorialIntegral_partition
    (factorialSupport_isCompact φ hφ) φ (factorialSupport_support φ)

/-- The displayed partition formula, literally with one signed factorial for
each block and one original-measure tensor variable for each block. -/
theorem multiplicityFactorialIntegral_partition_explicit (ξ : LocalCountingMeasure) {q : ℕ}
    (φ : (Fin q→ℝ)→𝕜) (hφ : HasCompactSupport φ) :
    multiplicityFactorialIntegral ξ φ hφ=
      ∑p : FactorialPartition q,
        (∏r : p.Roots,(-1:𝕜)^((p.block r.val).card-1)*
          (((p.block r.val).card-1).factorial:𝕜)) *
        ∫y : p.Roots→ℝ,φ (fun j=>y ⟨p.root j,p.root_root j⟩)
          ∂Measure.pi (fun _ : p.Roots=>ξ.measure) := by
  rw [multiplicityFactorialIntegral_partition]
  simp only [FactorialPartition.coefficient_cast_eq_prod_blocks,
    FactorialPartition.tensorIntegral,FactorialPartition.diagonal]
  rfl

/-- Any compact cutoff containing the test support, and any enumeration of its
particles with multiplicity, gives the same factorial integral. -/
theorem CompactParticleList.factorialIntegral_eq_multiplicity
    {ξ : LocalCountingMeasure} {K : Set ℝ} (l : CompactParticleList ξ K)
    (hK : IsCompact K) {q : ℕ} (φ : (Fin q→ℝ)→𝕜) (hφ : HasCompactSupport φ)
    (hbox : ∀y,(¬∀j,y j∈K)→φ y=0) :
    l.factorialIntegral φ=multiplicityFactorialIntegral ξ φ hφ := by
  rw [l.factorialIntegral_partition hK φ hbox,multiplicityFactorialIntegral_partition]

/-- The actual finite positive factorial measures on different compact cutoffs
agree on every test supported in both cutoffs. -/
theorem CompactParticleList.integral_factorialMeasure_eq_multiplicity
    {ξ : LocalCountingMeasure} {K : Set ℝ} (l : CompactParticleList ξ K)
    (hK : IsCompact K) {q : ℕ} (φ : (Fin q→ℝ)→𝕜) (hφ : HasCompactSupport φ)
    (hbox : ∀y,(¬∀j,y j∈K)→φ y=0) :
    (∫y,φ y ∂l.factorialMeasure q)=multiplicityFactorialIntegral ξ φ hφ := by
  rw [l.integral_factorialMeasure,l.factorialIntegral_eq_multiplicity hK φ hφ hbox]

/-- For a finite configuration the arbitrary-counting-measure definition
recovers exactly the original statistic over distinct labels, even when
several labels occupy the same location. -/
theorem multiplicityFactorialIntegral_eq_finite_labels
    (ξ : LocalCountingMeasure) {N q : ℕ} (x : Fin N→ℝ)
    (hξ : ξ.measure=∑i,Measure.dirac (x i))
    (φ : (Fin q→ℝ)→𝕜) (hφ : HasCompactSupport φ) :
    multiplicityFactorialIntegral ξ φ hφ=
      ∑t : Fin q→Fin N,if Function.Injective t then φ (fun j=>x (t j)) else 0 := by
  classical
  have hf := FactorialPartition.sum_injective_eq_partition_sum (q:=q) (α:=Fin N)
    (fun t=>φ (fun j=>x (t j)))
  have hd : (fun a b : Fin N=>Classical.propDecidable (a=b))=
      instDecidableEqFin N := Subsingleton.elim _ _
  rw [hd] at hf
  have hf' : (∑t : Fin q→Fin N,if Function.Injective t then φ (fun j=>x (t j)) else 0)=
      ∑p : FactorialPartition q,(p.coefficient:𝕜)*
      ∑a : p.Roots→Fin N,φ (fun j=>x (a ⟨p.root j,p.root_root j⟩)) := by
    simpa only using hf
  rw [multiplicityFactorialIntegral_partition,hf']
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  unfold FactorialPartition.tensorIntegral
  rw [hξ,pi_sum_dirac,integral_finset_sum_measure (fun _ _=>integrable_dirac)]
  simp only [integral_dirac]
  rfl

 theorem multiplicityFactorialIntegral_eq_factorialStatistic
    (ξ : LocalCountingMeasure) {N q : ℕ} (x : Fin N→ℝ)
    (hξ : ξ.measure=∑i,Measure.dirac (x i))
    (φ : (Fin q→ℝ)→ℝ) (hφ : HasCompactSupport φ) :
    multiplicityFactorialIntegral ξ φ hφ=factorialStatistic x φ :=
  multiplicityFactorialIntegral_eq_finite_labels ξ x hξ φ hφ

 theorem multiplicityFactorialIntegral_eq_complexFactorialStatistic
    (ξ : LocalCountingMeasure) {N q : ℕ} (x : Fin N→ℝ)
    (hξ : ξ.measure=∑i,Measure.dirac (x i))
    (φ : (Fin q→ℝ)→ℂ) (hφ : HasCompactSupport φ) :
    multiplicityFactorialIntegral ξ φ hφ=complexFactorialStatistic x φ :=
  multiplicityFactorialIntegral_eq_finite_labels ξ x hξ φ hφ

/-- In the simple case the literal partition formula also applies to the
existing product-measure definition used by target point processes. -/
theorem factorialIntegral_partition_of_simple (ξ : LocalCountingMeasure)
    (hs : ∀x,ξ.measure {x}≤1) {q : ℕ}
    (φ : (Fin q→ℝ)→ℝ) (hφ : HasCompactSupport φ) :
    factorialIntegral φ ξ=∑p : FactorialPartition q,(p.coefficient:ℝ)*p.tensorIntegral ξ φ := by
  unfold factorialIntegral
  rw [←multiplicityFactorialIntegral_eq_simple ξ hs φ hφ]
  exact multiplicityFactorialIntegral_partition ξ φ hφ

 theorem complexFactorialIntegral_partition_of_simple (ξ : LocalCountingMeasure)
    (hs : ∀x,ξ.measure {x}≤1) {q : ℕ}
    (φ : (Fin q→ℝ)→ℂ) (hφ : HasCompactSupport φ) :
    complexFactorialIntegral φ ξ=∑p : FactorialPartition q,(p.coefficient:ℂ)*p.tensorIntegral ξ φ := by
  unfold complexFactorialIntegral
  rw [←multiplicityFactorialIntegral_eq_simple ξ hs φ hφ]
  exact multiplicityFactorialIntegral_partition ξ φ hφ

end PolynomialWigner
