import PolynomialWigner.LoopEquations

/-! Compact pieces of a counting measure are genuine finite particle lists,
with repeated locations for multiplicities. Diagonal tensor integrals can
therefore be evaluated without any simplicity assumption. -/
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A finite list represents every particle in a compact restriction, retaining
separate labels at repeated locations. -/
structure CompactParticleList (ξ : LocalCountingMeasure) (K : Set ℝ) where
  count : ℕ
  position : Fin count → ℝ
  mem : ∀i,position i∈K
  measure_eq : ξ.measure.restrict K=∑i,Measure.dirac (position i)

namespace LocalCountingMeasure

def compactParticleList (ξ : LocalCountingMeasure) {K : Set ℝ} (hK : IsCompact K) :
    CompactParticleList ξ K := by
  exact Classical.choice (by
    obtain ⟨N,x,hx,hμ,_⟩ := ξ.exists_compact_particle_list_with_multiplicity hK
    exact ⟨⟨N,x,hx,hμ⟩⟩)

end LocalCountingMeasure

namespace CompactParticleList
variable {ξ : LocalCountingMeasure} {K : Set ℝ} (l : CompactParticleList ξ K)

 theorem mass_eq_count  : ξ.measure K=l.count := by
  have hh := congrArg (fun μ : Measure ℝ=>μ Set.univ) l.measure_eq
  simpa [Measure.restrict_apply] using hh

 theorem integral_pi_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι→ℝ)→V) :
    (∫y,f y ∂Measure.pi (fun _ : ι=>ξ.measure.restrict K))=
      ∑a : ι→Fin l.count,f (fun j=>l.position (a j)) := by
  classical
  rw [l.measure_eq,pi_sum_dirac,integral_finset_sum_measure (fun _ _=>integrable_dirac)]
  simp

 include l in
 theorem integrable_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι→ℝ)→V) :
    Integrable f (Measure.pi (fun _ : ι=>ξ.measure.restrict K)) := by
  classical
  rw [l.measure_eq,pi_sum_dirac]
  exact integrable_finset_sum_measure.mpr (fun _ _=>integrable_dirac)

end CompactParticleList

/-- Compact box support permits restriction in every tensor coordinate,
without any distinct-location indicator or simplicity premise. -/
theorem integral_pi_restrict_of_box_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [SigmaFinite μ] (K : Set ℝ) (hK : MeasurableSet K)
    (f : (ι→ℝ)→V) (hf : ∀y,(¬∀j,y j∈K)→f y=0) :
    (∫y,f y ∂Measure.pi (fun _ : ι=>μ))=
      ∫y,f y ∂Measure.pi (fun _ : ι=>μ.restrict K) := by
  classical
  rw [←Measure.restrict_pi_pi,←integral_indicator (MeasurableSet.univ_pi (fun _=>hK))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : ∀j,y j∈K
  · simp [hy]
  · simp [hy,hf y hy]

/-- Every coordinate of a partition is used by its block-diagonal map. This
surjectivity transfers compact support to the tensor variables. -/
theorem diagonal_box_support {q : ℕ} {ι : Type*} (r : Fin q→ι)
    (hr : Function.Surjective r) (K : Set ℝ) (φ : (Fin q→ℝ)→V)
    (hφ : ∀y,(¬∀j,y j∈K)→φ y=0) :
    ∀y : ι→ℝ,(¬∀j,y j∈K)→φ (fun j=>y (r j))=0 := by
  intro y hy
  apply hφ
  intro hall
  apply hy
  intro j
  obtain ⟨i,rfl⟩ := hr j
  exact hall i

namespace CompactParticleList
variable {ξ : LocalCountingMeasure} {K : Set ℝ} (l : CompactParticleList ξ K)

 theorem diagonal_integral_eq_sum {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hK : IsCompact K) (r : Fin q→ι) (hr : Function.Surjective r)
    (φ : (Fin q→ℝ)→V) (hφ : ∀y,(¬∀j,y j∈K)→φ y=0) :
    (∫y : ι→ℝ,φ (fun j=>y (r j)) ∂Measure.pi (fun _ : ι=>ξ.measure))=
      ∑a : ι→Fin l.count,φ (fun j=>l.position (a (r j))) := by
  rw [integral_pi_restrict_of_box_support ξ.measure K hK.measurableSet _
    (diagonal_box_support r hr K φ hφ)]
  exact l.integral_pi_eq_sum _

 include l in
 theorem diagonal_integrable {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hK : IsCompact K) (r : Fin q→ι) (hr : Function.Surjective r)
    (φ : (Fin q→ℝ)→V) (hφ : ∀y,(¬∀j,y j∈K)→φ y=0) :
    Integrable (fun y : ι→ℝ=>φ (fun j=>y (r j)))
      (Measure.pi (fun _ : ι=>ξ.measure)) := by
  have hs : Function.support (fun y : ι→ℝ=>φ (fun j=>y (r j))) ⊆
      Set.univ.pi (fun _=>K) := by
    intro y hy
    by_contra hh
    have he := diagonal_box_support r hr K φ hφ y (by simpa using hh)
    exact hy he
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  rw [IntegrableOn,Measure.restrict_pi_pi]
  exact l.integrable_pi _

end CompactParticleList

/-- The union of coordinate projections of the compact support is a canonical
one-dimensional compact cutoff for a factorial test. -/
def factorialSupport {q : ℕ} (φ : (Fin q→ℝ)→V) : Set ℝ :=
  ⋃j : Fin q,(fun y : Fin q→ℝ=>y j) '' tsupport φ

 theorem factorialSupport_isCompact {q : ℕ} (φ : (Fin q→ℝ)→V)
    (hφ : HasCompactSupport φ) : IsCompact (factorialSupport φ) := by
  exact isCompact_iUnion (fun j=>hφ.image (continuous_apply j))

 theorem factorialSupport_support {q : ℕ} (φ : (Fin q→ℝ)→V) :
    ∀y,(¬∀j,y j∈factorialSupport φ)→φ y=0 := by
  intro y hy
  by_contra hn
  apply hy
  intro j
  exact Set.mem_iUnion.mpr ⟨j,y,subset_tsupport φ hn,rfl⟩

/-- The actual distinct-label statistic of a compact particle list. This is
independent of locations being distinct. -/
def CompactParticleList.factorialIntegral {ξ : LocalCountingMeasure} {K : Set ℝ}
    (l : CompactParticleList ξ K) {q : ℕ} (φ : (Fin q→ℝ)→V) : V :=
  ∑t : Fin q→Fin l.count,if Function.Injective t then φ (fun j=>l.position (t j)) else 0

/-- The factorial integral of a compactly supported test against a counting
measure with arbitrary integer multiplicities, defined by its genuine finite
particle labels on the support. Cutoff and enumeration independence are proved
from the partition identity in `MultiplicityFactorialFormula`. -/
def multiplicityFactorialIntegral (ξ : LocalCountingMeasure) {q : ℕ}
    (φ : (Fin q→ℝ)→V) (hφ : HasCompactSupport φ) : V :=
  ((_root_.PolynomialWigner.LocalCountingMeasure.compactParticleList ξ) (factorialSupport_isCompact φ hφ)).factorialIntegral φ

 theorem CompactParticleList.factorialIntegral_eq_real {ξ : LocalCountingMeasure} {K : Set ℝ}
    (l : CompactParticleList ξ K) {q : ℕ} (φ : (Fin q→ℝ)→ℝ) :
    l.factorialIntegral φ=factorialStatistic l.position φ := rfl


 theorem CompactParticleList.position_injective_of_simple {ξ : LocalCountingMeasure}
    {K : Set ℝ} (l : CompactParticleList ξ K) (hs : ∀x,ξ.measure {x}≤1) :
    Function.Injective l.position := by
  classical
  intro i j he
  by_contra hij
  have hl : (2:ℝ≥0∞)≤∑a : Fin l.count,(Measure.dirac (l.position a)) {l.position i} := by
    calc
      (2:ℝ≥0∞)=∑a∈({i,j} : Finset (Fin l.count)),
          (Measure.dirac (l.position a)) {l.position i} := by simp [hij,he]; norm_num
      _ ≤ ∑a : Fin l.count,(Measure.dirac (l.position a)) {l.position i} :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hu : (ξ.measure.restrict K) {l.position i}≤1 :=
    (Measure.restrict_le_self (μ:=ξ.measure) (s:=K) {l.position i}).trans (hs _)
  rw [l.measure_eq,Measure.finset_sum_apply] at hu
  exact (by norm_num : ¬(2:ℝ≥0∞)≤1) (hl.trans hu)

 theorem CompactParticleList.factorialIntegral_eq_location_integral_of_simple
    {ξ : LocalCountingMeasure} {K : Set ℝ} (l : CompactParticleList ξ K)
    (hK : IsCompact K) (hs : ∀x,ξ.measure {x}≤1) {q : ℕ}
    (φ : (Fin q→ℝ)→V) (hφ : ∀y,(¬∀j,y j∈K)→φ y=0) :
    l.factorialIntegral φ=
      ∫y : Fin q→ℝ,if Function.Injective y then φ y else 0
        ∂Measure.pi (fun _ : Fin q=>ξ.measure) := by
  classical
  have hbox : ∀y : Fin q→ℝ,(¬∀j,y j∈K)→
      (if Function.Injective y then φ y else 0)=0 := by
    intro y hy
    simp [hφ y hy]
  rw [integral_pi_restrict_of_box_support ξ.measure K hK.measurableSet _ hbox,
    l.integral_pi_eq_sum]
  unfold CompactParticleList.factorialIntegral
  apply Finset.sum_congr rfl
  intro a _
  have he : Function.Injective (fun j=>l.position (a j)) ↔ Function.Injective a :=
    ⟨fun h i j hij=>h (congrArg l.position hij),
      fun h=>(l.position_injective_of_simple hs).comp h⟩
  simp only [he]

 theorem multiplicityFactorialIntegral_eq_simple {q : ℕ} (ξ : LocalCountingMeasure)
    (hs : ∀x,ξ.measure {x}≤1) (φ : (Fin q→ℝ)→V) (hφ : HasCompactSupport φ) :
    multiplicityFactorialIntegral ξ φ hφ=
      ∫y : Fin q→ℝ,if Function.Injective y then φ y else 0
        ∂Measure.pi (fun _ : Fin q=>ξ.measure) :=
  ((_root_.PolynomialWigner.LocalCountingMeasure.compactParticleList ξ) (factorialSupport_isCompact φ hφ)).factorialIntegral_eq_location_integral_of_simple
    (factorialSupport_isCompact φ hφ) hs φ (factorialSupport_support φ)


/-- A compact factorial measure is a finite positive sum of Dirac measures over
distinct particle labels, so coincident locations carry their correct falling
multiplicities. -/
def CompactParticleList.factorialMeasure {ξ : LocalCountingMeasure} {K : Set ℝ}
    (l : CompactParticleList ξ K) (q : ℕ) : Measure (Fin q→ℝ) :=
  ∑t : Fin q→Fin l.count,if Function.Injective t then
    Measure.dirac (fun j=>l.position (t j)) else 0

 theorem CompactParticleList.integrable_factorialMeasure {ξ : LocalCountingMeasure} {K : Set ℝ}
    (l : CompactParticleList ξ K) {q : ℕ} (φ : (Fin q→ℝ)→V) :
    Integrable φ (l.factorialMeasure q) := by
  classical
  apply integrable_finset_sum_measure.mpr
  intro t _
  split_ifs
  · exact integrable_dirac
  · exact integrable_zero_measure

 theorem CompactParticleList.integral_factorialMeasure {ξ : LocalCountingMeasure} {K : Set ℝ}
    (l : CompactParticleList ξ K) {q : ℕ} (φ : (Fin q→ℝ)→V) :
    (∫y,φ y ∂l.factorialMeasure q)=l.factorialIntegral φ := by
  classical
  unfold factorialMeasure factorialIntegral
  rw [integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> simp
  · intro t _
    split_ifs
    · exact integrable_dirac
    · exact integrable_zero_measure

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  LocalCountingMeasure.compactParticleList)
end BourgadeHuang
