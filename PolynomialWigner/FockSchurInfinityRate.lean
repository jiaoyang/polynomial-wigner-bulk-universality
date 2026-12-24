import PolynomialWigner.FockSchurBounds
import Mathlib.Analysis.Asymptotics.Lemmas

/-! The explicit `O(1/|z|)` remainder in (2.19), along arbitrary complex
directions. The background is the actual nonzero auxiliary vacuum limit. -/
noncomputable section
open scoped BigOperators Topology
open Filter Asymptotics
namespace PolynomialWigner

private theorem matrix_const_mul_isBigO {α R E m n p : Type*}
    [NormedRing R] [Norm E] [Fintype n]
    (l : Filter α) (g : α → E) (A : Matrix m n R) (B : α → Matrix n p R)
    (hB : ∀i j,(fun x=>B x i j)=O[l] g) (i : m) (j : p) :
    (fun x=>(A*B x) i j)=O[l] g := by
  simp only [Matrix.mul_apply]
  exact IsBigO.sum (fun b _=>(hB b j).const_mul_left (A i b))

private theorem matrix_mul_const_isBigO {α R E m n p : Type*}
    [NormedRing R] [Norm E] [Fintype n]
    (l : Filter α) (g : α → E) (A : α → Matrix m n R) (B : Matrix n p R)
    (hA : ∀i j,(fun x=>A x i j)=O[l] g) (i : m) (j : p) :
    (fun x=>(A x*B) i j)=O[l] g := by
  simp only [Matrix.mul_apply]
  apply IsBigO.sum
  intro b _
  have hb : (fun x=>A x i b*B b j)=O[l] (fun x=>A x i b) :=
    (isBigOWith_of_le' l (c:=‖B b j‖) (fun x=>by
      simpa only [mul_comm] using norm_mul_le (A x i b) (B b j))).isBigO
  exact hb.trans (hA i b)

namespace FockSchurRealization
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Pencil k (Fintype.card ι)} (S : FockSchurRealization (ι := ι) L)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem resolvent_isBigO_inv : S.resolvent=O[cocompact ℂ] (fun z:ℂ=>z⁻¹) := by
  have h := (spectrum.resolvent_isBigO_inv (𝕜:=ℂ) S.polynomial).neg_left
  rw [Metric.cobounded_eq_cocompact] at h
  apply h.congr_left
  intro z
  simp only [resolvent, _root_.resolvent, Algebra.algebraMap_eq_smul_one,
    ←ring_inverse_neg,neg_sub]

/-- Every actual operator block differs from its auxiliary background at the
ordinary scalar resolvent rate. This statement includes real directions. -/
theorem blockInverse_sub_limit_entry_isBigO (i j : Unit ⊕ ι) :
    (fun z=>S.blockInverse z i j-S.blockLimit i j)=O[cocompact ℂ] (fun z:ℂ=>z⁻¹) := by
  let U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
    Matrix.fromBlocks 1 0 (-(S.auxiliaryInverse*S.column)) 1
  let V : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
    Matrix.fromBlocks 1 (-(S.column.conjTranspose*S.auxiliaryInverse)) 0 1
  let T : ℂ → Matrix (Unit ⊕ ι) (Unit ⊕ ι) (Fock.Operator k) :=
    fun z=>Matrix.fromBlocks (fun _ _ : Unit=>S.resolvent z) 0 0 0
  have hT (a b : Unit ⊕ ι) : (fun z=>T z a b)=O[cocompact ℂ] (fun z:ℂ=>z⁻¹) := by
    rcases a with a|a <;> rcases b with b|b
    · exact S.resolvent_isBigO_inv
    all_goals exact isBigO_zero _ _
  have he (z : ℂ) : S.blockInverse z-S.blockLimit=U*T z*V := by
    have hbg : U*S.blockLimit*V=S.blockLimit := by
      simp [U,V,blockLimit,Matrix.fromBlocks_multiply]
    have hdiff :
        Matrix.fromBlocks (fun _ _ : Unit=>S.resolvent z) 0 0 S.auxiliaryInverse-
          S.blockLimit=T z := by
      ext a b
      rcases a with a|a <;> rcases b with b|b <;>
        simp [blockLimit,T,Matrix.fromBlocks]
    change U*Matrix.fromBlocks (fun _ _ : Unit=>S.resolvent z) 0 0
      S.auxiliaryInverse*V-S.blockLimit=U*T z*V
    rw [←hbg,←Matrix.sub_mul,←Matrix.mul_sub,hdiff]
  have h := matrix_mul_const_isBigO (cocompact ℂ) (fun z:ℂ=>z⁻¹)
    (fun z=>U*T z) V
    (matrix_const_mul_isBigO (cocompact ℂ) (fun z:ℂ=>z⁻¹) U T hT) i j
  exact h.congr_left (fun z=>congrArg (fun A=>A i j) (he z).symm)

/-- Literal rate in (2.19), with the actual vacuum-compressed auxiliary limit. -/
theorem M_sub_limit_isBigO :
    (fun z=>S.M z-S.limit)=O[cocompact ℂ] (fun z:ℂ=>z⁻¹) := by
  apply isBigO_pi.mpr
  intro i
  apply isBigO_pi.mpr
  intro j
  let a := (distinguishedIndexEquiv ι).symm i
  let b := (distinguishedIndexEquiv ι).symm j
  have hb : (fun z=>Fock.expectation (S.blockInverse z a b-S.blockLimit a b))
      =O[cocompact ℂ] (fun z=>S.blockInverse z a b-S.blockLimit a b) := by
    apply IsBigO.of_bound'
    exact Eventually.of_forall (fun z=>
      Fock.norm_expectation_le (S.blockInverse z a b-S.blockLimit a b))
  have h := hb.trans (S.blockInverse_sub_limit_entry_isBigO a b)
  apply h.congr_left
  intro z
  simp only [map_sub]
  rfl

/-- An explicit eventually uniform norm estimate, equivalent to the article's
`M(z)=M∞+O(|z|⁻¹)` notation. -/
theorem eventually_norm_M_sub_limit_le :
    ∃C:ℝ,0<C ∧ ∀ᶠ z in cocompact ℂ,‖S.M z-S.limit‖≤C/‖z‖ := by
  obtain ⟨C,hC,h⟩ := S.M_sub_limit_isBigO.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h.bound] with z hz
  simpa only [norm_inv,div_eq_mul_inv] using hz

end FockSchurRealization
end PolynomialWigner
