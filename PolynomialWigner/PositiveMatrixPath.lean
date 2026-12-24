import PolynomialWigner.DysonImaginaryIdentity
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Positive-definite continuation along a continuous finite matrix path.
The upgrade from semidefinite to definite prevents a first exit. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
open Set Filter Matrix
namespace PolynomialWigner
set_option maxHeartbeats 1200000
variable {n : Type*} [Fintype n] [DecidableEq n]

private def matrixQuadraticReal (A : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (dotProduct (star x) (A *ᵥ x)).re

private theorem continuous_matrixQuadraticReal :
    Continuous (fun p : Matrix n n ℂ × (n → ℂ) => matrixQuadraticReal p.1 p.2) := by
  unfold matrixQuadraticReal dotProduct Matrix.mulVec
  fun_prop

private theorem matrixQuadratic_im_zero (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (x : n → ℂ) : (dotProduct (star x) (A *ᵥ x)).im=0 := by
  have he : dotProduct (star x) (A *ᵥ x) = star (dotProduct (star x) (A *ᵥ x)) := by
    calc
      _ = star (dotProduct (star (A *ᵥ x)) x) := star_dotProduct _ _
      _ = star (dotProduct (star x) (A *ᵥ x)) := by
        rw [Matrix.star_mulVec,hA.eq,←dotProduct_mulVec]
  have hi := congrArg Complex.im he
  simpa only [Complex.star_def,Complex.conj_im] using (show (dotProduct (star x) (A *ᵥ x)).im=0 by
    simp only [Complex.star_def,Complex.conj_im] at hi
    linarith)

private theorem matrixQuadraticReal_smul (A : Matrix n n ℂ) (r : ℝ) (x : n → ℂ) :
    matrixQuadraticReal A (r • x)=r^2*matrixQuadraticReal A x := by
  unfold matrixQuadraticReal
  rw [star_smul,star_trivial,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [Complex.smul_re,smul_eq_mul]
  ring

private theorem quadratic_positive_of_unit (A : Matrix n n ℂ)
    (h : ∀x : n→ℂ,‖x‖=1 → 0<matrixQuadraticReal A x) :
    ∀x : n→ℂ,x≠0 → 0<matrixQuadraticReal A x := by
  intro x hx
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hp := h (‖x‖⁻¹ • x) hu
  rw [matrixQuadraticReal_smul] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

private def UnitQuadraticPositive (A : Matrix n n ℂ) : Prop :=
  ∀x : n→ℂ,‖x‖=1 → 0<matrixQuadraticReal A x

private theorem isOpen_unitQuadraticPositive :
    IsOpen {A : Matrix n n ℂ | UnitQuadraticPositive A} := by
  let U := Metric.sphere (0 : n→ℂ) 1
  have hU : IsCompact U := isCompact_sphere _ _
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have hc : Continuous (fun p : Matrix n n ℂ × U => matrixQuadraticReal p.1 p.2.val) :=
    continuous_matrixQuadraticReal.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hb : IsClosed {p : Matrix n n ℂ × U | matrixQuadraticReal p.1 p.2.val ≤ 0} :=
    isClosed_le hc continuous_const
  have ho := (isClosedMap_fst_of_compactSpace _ hb).isOpen_compl
  convert ho using 1
  ext A
  simp only [Set.mem_setOf_eq,UnitQuadraticPositive,Set.mem_compl_iff,Set.mem_image,Prod.exists,
    not_exists,not_and,forall_exists_index,Subtype.forall,Metric.mem_sphere,dist_zero_right]
  constructor
  · intro h B a ha hq hBA
    subst B
    exact (not_le_of_gt (h a (by simpa [U] using ha))) hq
  · intro h a ha
    by_contra hn
    exact h A a (by simpa [U] using ha) (le_of_not_gt hn) rfl

private theorem posDef_iff_unitQuadraticPositive (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    A.PosDef ↔ UnitQuadraticPositive A := by
  constructor
  · intro h x hx
    exact h.re_dotProduct_pos (by intro hz; simp [hz] at hx)
  · intro h
    refine ⟨hA,?_⟩
    intro x hx
    apply RCLike.pos_iff.mpr
    exact ⟨quadratic_positive_of_unit A h x hx,matrixQuadratic_im_zero A hA x⟩

private theorem isClosed_nonnegativeQuadratic :
    IsClosed {A : Matrix n n ℂ | ∀x : n→ℂ,0≤matrixQuadraticReal A x} := by
  have he : {A : Matrix n n ℂ | ∀x : n→ℂ,0≤matrixQuadraticReal A x} =
      ⋂x : n→ℂ,{A : Matrix n n ℂ | 0≤matrixQuadraticReal A x} := by ext A; simp
  rw [he]
  apply isClosed_iInter
  intro x
  exact isClosed_le continuous_const (continuous_matrixQuadraticReal.comp (continuous_id.prodMk continuous_const))

/-- A continuous Hermitian path that cannot have a singular semidefinite
matrix remains positive definite when it starts positive definite. -/
theorem posDef_continuous_path (A : ℝ → Matrix n n ℂ)
    (hc : ContinuousOn A (Set.Icc 0 1))
    (hHerm : ∀t∈Set.Icc (0:ℝ) 1,(A t).IsHermitian)
    (h0 : (A 0).PosDef)
    (hupgrade : ∀t∈Set.Icc (0:ℝ) 1,(A t).PosSemidef → (A t).PosDef) :
    ∀t∈Set.Icc (0:ℝ) 1,(A t).PosDef := by
  let C := A '' Set.Icc (0:ℝ) 1
  let U : Set (Matrix n n ℂ) := {M | UnitQuadraticPositive M}
  let V : Set (Matrix n n ℂ) := {M | ∀x : n→ℂ,0≤matrixQuadraticReal M x}
  have hCU : C ⊆ U := by
    apply (isPreconnected_Icc.image A hc).subset_of_closure_inter_subset
      isOpen_unitQuadraticPositive
    · refine ⟨A 0,⟨0,by constructor <;> norm_num,rfl⟩,?_⟩
      exact (posDef_iff_unitQuadraticPositive (A 0) h0.1).mp h0
    · intro M hM
      have hUV : U ⊆ V := by
        intro B hB x
        by_cases hx : x=0
        · simp [matrixQuadraticReal,hx]
        · exact (quadratic_positive_of_unit B hB x hx).le
      have hMV : M∈V := (closure_minimal hUV isClosed_nonnegativeQuadratic) hM.1
      obtain ⟨t,ht,rfl⟩ := hM.2
      apply (posDef_iff_unitQuadraticPositive (A t) (hHerm t ht)).mp
      apply hupgrade t ht
      refine ⟨hHerm t ht,?_⟩
      intro x
      exact RCLike.nonneg_iff.mpr ⟨hMV x,matrixQuadratic_im_zero (A t) (hHerm t ht) x⟩
  intro t ht
  exact (posDef_iff_unitQuadraticPositive (A t) (hHerm t ht)).mpr (hCU ⟨t,ht,rfl⟩)

/-- Simultaneous positive-definite continuation for finitely many coupled blocks.
The semidefinite-to-definite upgrade may use all blocks at once. -/
theorem posDef_continuous_family_path {ι : Type*} [Finite ι]
    (A : ℝ → ι → Matrix n n ℂ)
    (hc : ∀i, ContinuousOn (fun t => A t i) (Set.Icc 0 1))
    (hHerm : ∀t∈Set.Icc (0:ℝ) 1,∀i,(A t i).IsHermitian)
    (h0 : ∀i,(A 0 i).PosDef)
    (hupgrade : ∀t∈Set.Icc (0:ℝ) 1,
      (∀i,(A t i).PosSemidef) → ∀i,(A t i).PosDef) :
    ∀t∈Set.Icc (0:ℝ) 1,∀i,(A t i).PosDef := by
  let C := A '' Set.Icc (0:ℝ) 1
  let U : Set (ι → Matrix n n ℂ) := {M | ∀i, UnitQuadraticPositive (M i)}
  let V : Set (ι → Matrix n n ℂ) := {M | ∀i,∀x : n→ℂ,0≤matrixQuadraticReal (M i) x}
  have hU : IsOpen U := by
    have he : U = ⋂i, (fun M : ι → Matrix n n ℂ => M i) ⁻¹'
        {B | UnitQuadraticPositive B} := by ext M; simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_unitQuadraticPositive.preimage (continuous_apply i)
  have hV : IsClosed V := by
    have he : V = ⋂i, (fun M : ι → Matrix n n ℂ => M i) ⁻¹'
        {B | ∀x : n→ℂ,0≤matrixQuadraticReal B x} := by ext M; simp [V]
    rw [he]
    exact isClosed_iInter fun i => isClosed_nonnegativeQuadratic.preimage (continuous_apply i)
  have hCU : C ⊆ U := by
    apply (isPreconnected_Icc.image A (continuousOn_pi.mpr hc)).subset_of_closure_inter_subset hU
    · refine ⟨A 0,⟨0,by constructor <;> norm_num,rfl⟩,?_⟩
      intro i
      exact (posDef_iff_unitQuadraticPositive (A 0 i) (h0 i).1).mp (h0 i)
    · intro M hM
      have hUV : U ⊆ V := by
        intro B hB i x
        by_cases hx : x=0
        · simp [matrixQuadraticReal,hx]
        · exact (quadratic_positive_of_unit (B i) (hB i) x hx).le
      have hMV : M∈V := (closure_minimal hUV hV) hM.1
      obtain ⟨t,ht,rfl⟩ := hM.2
      have hPSD : ∀i,(A t i).PosSemidef := by
        intro i
        refine ⟨hHerm t ht i,?_⟩
        intro x
        exact RCLike.nonneg_iff.mpr
          ⟨hMV i x,matrixQuadratic_im_zero (A t i) (hHerm t ht i) x⟩
      intro i
      exact (posDef_iff_unitQuadraticPositive (A t i) (hHerm t ht i)).mp
        (hupgrade t ht hPSD i)
  intro t ht i
  exact (posDef_iff_unitQuadraticPositive (A t i) (hHerm t ht i)).mpr (hCU ⟨t,ht,rfl⟩ i)

end PolynomialWigner
