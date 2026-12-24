import PolynomialWigner.WignerColoredWalkMoments
import PolynomialWigner.IsolatedWordCancellation
import PolynomialWigner.SingletonCenteredWord

/-! Actual centered joint moments of colored Wigner walks. Their only surviving
diagrams have no singleton edges and no isolated walk. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

def centeredColoredWalkProduct {N n r : ℕ} (c : Fin n→Fin k)
    (w : Fin r→Fin (n+1)→Fin N) (δ : Fin r→Bool) : Ω→ℂ :=
  centeredProduct (μ:=μ) Finset.univ (fun a ω=>
    mixedWord (coloredWalkEntryLabel c (w a))
      (fun j=>(δ a).xor (walkEntryConjugation (w a) j))
      (fun i : EntryIndex k N=>W.X N i.1 ω i.2.val.1 i.2.val.2))

 theorem centeredColoredWalkProduct_integrable {N n r : ℕ} (c : Fin n→Fin k)
    (w : Fin r→Fin (n+1)→Fin N) (δ : Fin r→Bool) :
    Integrable (W.centeredColoredWalkProduct c w δ) μ := by
  exact integrable_centered_mixedWords
    (fun i : EntryIndex k N=>fun ω=>W.X N i.1 ω i.2.val.1 i.2.val.2)
    (fun i=>W.measurable_entry N i.1 i.2.val.1 i.2.val.2) (W.independent_entries N)
    Finset.univ (fun i p _=>W.moment_integrable N i.1 i.2.val.1 i.2.val.2 p)
    (fun a=>coloredWalkEntryLabel c (w a)) (fun a j=>(δ a).xor (walkEntryConjugation (w a) j))

 theorem norm_integral_centeredColoredWalkProduct_le {N n r : ℕ} (hN : 0<N)
    (c : Fin n→Fin k) (w : Fin r→Fin (n+1)→Fin N) (δ : Fin r→Bool) :
    ‖∫ω,W.centeredColoredWalkProduct c w δ ω ∂μ‖≤
      (2*(W.entryMomentBase (r*n)*(Real.sqrt N)⁻¹)^n)^r := by
  have hh := norm_integral_centered_mixedWords_le
    (fun i : EntryIndex k N=>fun ω=>W.X N i.1 ω i.2.val.1 i.2.val.2)
    (fun i=>W.measurable_entry N i.1 i.2.val.1 i.2.val.2) (W.independent_entries N)
    (Finset.univ : Finset (Fin r)) (fun i p _=>W.moment_integrable N i.1 i.2.val.1 i.2.val.2 p)
    (W.entryMomentBase (r*n)*(Real.sqrt N)⁻¹)
    (mul_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one _)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (fun i p hp=>W.entry_moment_le_base (r*n) p N hN (by simpa using hp) i.1 i.2.val.1 i.2.val.2)
    (fun a=>coloredWalkEntryLabel c (w a)) (fun a j=>(δ a).xor (walkEntryConjugation (w a) j))
  simpa only [Finset.card_univ,Fintype.card_fin] using hh

/-- A coordinate appearing at a unique edge position cancels after centering. -/
theorem integral_centeredColoredWalkProduct_zero_of_unique {N n r : ℕ}
    (c : Fin n→Fin k) (w : Fin r→Fin (n+1)→Fin N) (δ : Fin r→Bool)
    (a : Fin r) (j : Fin n)
    (hu : ∀b l,orderedEdge (w b l.castSucc) (w b l.succ)=
      orderedEdge (w a j.castSucc) (w a j.succ)→b=a∧l=j) :
    (∫ω,W.centeredColoredWalkProduct c w δ ω ∂μ)=0 := by
  apply integral_centered_mixedWords_zero_of_singleton
    (fun i : EntryIndex k N=>fun ω=>W.X N i.1 ω i.2.val.1 i.2.val.2)
    (fun i=>W.measurable_entry N i.1 i.2.val.1 i.2.val.2) (W.independent_entries N)
    (fun i=>W.centered N i.1 i.2.val.1 i.2.val.2)
    Finset.univ (fun i p _=>W.moment_integrable N i.1 i.2.val.1 i.2.val.2 p)
    _ _ a (Finset.mem_univ _) j
  intro b _ l h
  exact hu b l (congrArg (fun i : EntryIndex k N=>i.2.val) h)

/-- An isolated walk cancels because its entire coordinate block is independent
of every remaining centered word. -/
theorem integral_centeredColoredWalkProduct_zero_of_isolated {N n r : ℕ}
    (c : Fin n→Fin k) (w : Fin r→Fin (n+1)→Fin N) (δ : Fin r→Bool)
    (a : Fin r) (his : ∀b,b≠a→Disjoint (walkEdges (w a)) (walkEdges (w b))) :
    (∫ω,W.centeredColoredWalkProduct c w δ ω ∂μ)=0 := by
  apply integral_centered_mixedWords_zero_of_isolated
    (fun i : EntryIndex k N=>fun ω=>W.X N i.1 ω i.2.val.1 i.2.val.2)
    (fun i=>W.measurable_entry N i.1 i.2.val.1 i.2.val.2) (W.independent_entries N)
    Finset.univ _ _ a (Finset.mem_univ _) _
    (fun i p _=>W.moment_integrable N i.1 i.2.val.1 i.2.val.2 p)
  apply Finset.disjoint_left.mpr
  intro i hia hib
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hia
  obtain ⟨b,hb,hib⟩ := Finset.mem_biUnion.mp hib
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hib
  have he : orderedEdge (w a j.castSucc) (w a j.succ)=
      orderedEdge (w b l.castSucc) (w b l.succ) :=
    congrArg (fun i : EntryIndex k N=>i.2.val) (hj.trans hl.symm)
  have hma : orderedEdge (w a j.castSucc) (w a j.succ)∈walkEdges (w a) := by
    simp only [walkEdges,Finset.mem_image]
    exact ⟨j,Finset.mem_univ _,rfl⟩
  have hmb : orderedEdge (w a j.castSucc) (w a j.succ)∈walkEdges (w b) := by
    simp only [walkEdges,Finset.mem_image]
    exact ⟨l,Finset.mem_univ _,he.symm⟩
  exact Finset.disjoint_left.mp (his b (Finset.mem_erase.mp hb).1) hma hmb

end WignerInput
end PolynomialWigner
