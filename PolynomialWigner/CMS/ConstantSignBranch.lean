import PolynomialWigner.LoopEquations

/-! The actual canonical physical branch for a common sign has no correction.
The assertion is derived from the full radial uniqueness theorem. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace PolynomialWigner.CMS

theorem wordDerivative_const {d : ℕ} (w : List (Fin d)) (c : ℂ) :
    wordDerivative w (fun _ : Point d=>c)=fun _=>if w=[] then c else 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [wordDerivative,ih]
    funext z
    simp [coordDeriv]

theorem squareFreeDerivative_const {d : ℕ} (S : Finset (Fin d)) (c : ℂ) :
    squareFreeDerivative S (fun _ : Point d=>c)=fun _=>if S=∅ then c else 0 := by
  simp [squareFreeDerivative,wordDerivative_const]

namespace SectorialData
variable {d : ℕ} (D : SectorialData d)

theorem connection_empty_column_of_const_solution
    (hf : D.IsSolution (fun _=>1)) {z : Point d} (hz : z∈OrderedDomain d)
    (i : Fin d) (S : Finset (Fin d)) : D.connection i z S ∅=0 := by
  have h := D.coordDeriv_squareFreeDerivative_eq_connection hf S i hz
  simp only [squareFreeDerivative_const] at h
  simpa [coordDeriv,mul_ite] using h.symm

theorem scaledRadialAction_const_solution
    (hf : D.IsSolution (fun _=>1)) {z : Point d} (hz : z∈OrderedDomain d)
    (ω : Point d) {t : ℂ} (ht : t≠0) (S : Finset (Fin d)) :
    D.scaledRadialAction ω z t (fun T=>if T=∅ then 1 else 0) S=0 := by
  let X : Finset (Fin d)→ℂ := fun T=>if T=∅ then 1 else 0
  have hw (T) : t^T.card*X T=X T := by
    by_cases hT : T=∅ <;> simp [X,hT]
  have hd : (S.card:ℂ)/t*X S=0 := by
    by_cases hS : S=∅ <;> simp [X,hS]
  have hs (i) : (∑T,D.connection i z S T*X T)=0 := by
    simpa [X,mul_ite] using (_root_.PolynomialWigner.CMS.SectorialData.connection_empty_column_of_const_solution D) hf hz i S
  have h := D.scaled_connection_action ω z S X ht
  simp only [hw,hs,mul_zero,Finset.sum_const_zero,hd,zero_add] at h
  exact h.symm

theorem general_const_sign_isSolution {d : ℕ} (β : ℂ) (c : Fin d→ℂ) (σ : Sign) :
    (general β c (fun _=>σ)).IsSolution (fun _=>1) := by
  refine ⟨analyticOnNhd_const,?_⟩
  intro z hz i
  rw [operator_general β c (fun _=>σ) i _ hz]
  have hc (i j : Fin d) : couplingExponent β c (fun _=>σ) i j=0 := by
    simp [couplingExponent,←sq,signValue_sq]
  simp [sectorialOperator,coordDeriv,secondPartial,generalBranchPotential,
    branchCorrection,branchCorrectionDerivative,hc]

end SectorialData
namespace RadialConstructionData
variable {d : ℕ} (P : RadialConstructionData d)

theorem normalizedGerm_eq_one_of_const_solution
    (hf : P.D.IsSolution (fun _=>1)) {z : Point d} (hz : z∈OrderedGapDomain d P.radius) :
    P.normalizedGerm z=1 := by
  let Y0 : EmptyBanach P.radius := BoundedContinuousFunction.const _ 1
  let Z : RadialBanach d P.radius := 0
  have hlim : Tendsto Y0 atTop (𝓝 (1:EmptyVector)) := tendsto_const_nhds
  have hY : ∀t : Tail P.radius,P.radius<t.val → ∀S : Finset (Fin d),
      HasDerivAt (fun s=>subsetVector (tailExtension Y0 s ())
        (tailExtension (boundedUnweight P.radius_pos Z) s) S)
      (P.D.scaledRadialAction (shiftedDirection P.sign)
        (sectorialRay P.sign z P.radius t) (t:ℝ)
        (subsetVector (Y0 t ()) (boundedUnweight P.radius_pos Z t)) S) t.val := by
    intro t ht S
    have hz' : sectorialRay P.sign z P.radius t∈OrderedDomain d :=
      orderedGapDomain_subset_orderedDomain P.radius_pos.le
        (shiftedRay_mem_orderedGapDomain P.sign hz (sub_nonneg.mpr t.property))
    have hv : subsetVector (Y0 t ()) (boundedUnweight P.radius_pos Z t)=
        fun T : Finset (Fin d)=>if T=∅ then 1 else 0 := by
      funext T
      by_cases hT : T=∅ <;> simp [Y0,Z,subsetVector,hT,Finset.nonempty_iff_ne_empty]
    rw [hv,(_root_.PolynomialWigner.CMS.SectorialData.scaledRadialAction_const_solution P.D) hf hz' _ (Complex.ofReal_ne_zero.mpr (P.radius_pos.trans ht).ne')]
    convert hasDerivAt_const t.val (if S=∅ then (1:ℂ) else 0) using 1
    funext s
    by_cases hS : S=∅ <;> simp [Y0,Z,subsetVector,tailExtension,hS,Finset.nonempty_iff_ne_empty]
  have h := (P.full_radial_unique hz Y0 Z hlim hY).2
  rw [normalizedGerm,←h]
  rfl

/-- All-equal-sign canonical branches are the literal pure exponential. -/
theorem physicalBranch_const_sign {β : ℝ} (hβ : 0<β) (c : Fin d→ℂ)
    (σ : Sign) (hc : ∀i,c i= -1 ∨ c i=(β:ℂ)/2) {z : Point d}
    (hz : z∈OrderedGapDomain d (physical hβ c (fun _=>σ) hc).radius) :
    physicalBranch hβ c (fun _=>σ) hc z=
      Complex.exp (generalRayPhase c (fun _=>σ) z) := by
  rw [physicalBranch,normalizedGerm_eq_one_of_const_solution (physical hβ c (fun _=>σ) hc)
    (SectorialData.general_const_sign_isSolution (β:ℂ) c σ) hz,mul_one]
  simp [generalBranch,generalBranchLog,generalRayPhase,couplingExponent,←sq,signValue_sq]

end RadialConstructionData
end PolynomialWigner.CMS

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  CMS.RadialConstructionData.normalizedGerm_eq_one_of_const_solution
  CMS.RadialConstructionData.physicalBranch_const_sign
  CMS.SectorialData.connection_empty_column_of_const_solution
  CMS.SectorialData.general_const_sign_isSolution
  CMS.SectorialData.scaledRadialAction_const_solution)
end BourgadeHuang
