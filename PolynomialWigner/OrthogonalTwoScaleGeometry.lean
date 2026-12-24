import PolynomialWigner.LoopEquations

/-! Actual chamber geometry and neutral target phase for the two-scale
orthogonal coefficient comparisons. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PolynomialWigner.OrthogonalCMS

 theorem twoScaleRay_eventually_sectorialChamber {q : ℕ}
    (ξ δ : Fin (q+(q+q)) → ℝ) (ε η : Fin q → CMS.Sign) (k : ℕ)
    (hξ : StrictMono ξ) :
    ∀ᶠr : ℝ in atTop,CMS.twoScaleRay ξ δ (branchSigns ε η) k r∈sectorialChamber η := by
  filter_upwards [CMS.twoScaleRay_eventually_orderedGapDomain ξ δ (branchSigns ε η) k hξ
    (sectorialRadius q),CMS.twoScaleRay_eventually_halfPlane ξ δ (branchSigns ε η) k]
    with r hr hs
  refine ⟨hr,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  simpa only [chamberSigns,branchSigns,Fin.append_right] using hs (Fin.natAdd q j)

 theorem generalRayPhase_twoScale_zero_offset {q : ℕ}
    (ξ : Fin (q+(q+q)) → ℝ) (ε η : Fin q → CMS.Sign) (k : ℕ) (r : ℝ) :
    (CMS.generalRayPhase (charges q) (branchSigns ε η)
      (CMS.twoScaleRay ξ (fun _=>0) (branchSigns ε η) k r)).re=0 := by
  rw [charges_eq_real,CMS.generalRayPhase_twoScale_target,sum_realCharges]
  simp

 theorem balancedRayOffset_eq_append (q : ℕ) :
    balancedRayOffset q=Fin.append (fun _ : Fin q => (1:ℝ)) (fun _ : Fin (q+q) => (-1:ℝ)) := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [balancedRayOffset,Fin.append_left]
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) j <;>
      simp only [balancedRayOffset,Fin.append_left,Fin.append_right]

 theorem zero_offset_eq_append (q : ℕ) :
    (fun _ : Fin (q+(q+q)) => (0:ℝ))=
      Fin.append (fun _ : Fin q => (0:ℝ)) (fun _ : Fin (q+q) => (0:ℝ)) := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
    simp only [Fin.append_left,Fin.append_right]

end PolynomialWigner.OrthogonalCMS
