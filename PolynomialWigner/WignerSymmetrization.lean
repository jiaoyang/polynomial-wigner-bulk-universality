import PolynomialWigner.WignerTruncation
import PolynomialWigner.GaussianPatternComparison
import PolynomialWigner.SymmetricMatrixMoments

/-! Actual independent-copy symmetrization of centered truncated Wigner
matrices, with a comparison valid simultaneously in growing trace orders. -/
noncomputable section
open scoped BigOperators Matrix.L2OpNorm
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
set_option maxHeartbeats 700000

local instance wignerSymmMatrixMeasurableSpace (N : ℕ) :
    MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin N→Fin N→ℂ))
local instance wignerSymmMatrixBorelSpace (N : ℕ) :
    BorelSpace (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (BorelSpace (Fin N→Fin N→ℂ))

theorem integral_bounded_norm_pow_add_two_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω→E} (hf : Measurable f)
    {B : ℝ} (hB : 0≤B) (hb : ∀x,‖f x‖≤B) (p : ℕ) :
    (∫x,‖f x‖^(p+2) ∂μ)≤B^p*(∫x,‖f x‖^2 ∂μ) := by
  rw [←integral_const_mul]
  apply integral_mono (integrable_bounded_norm_pow hf hB hb _)
    ((integrable_bounded_norm_pow hf hB hb 2).const_mul _)
  intro x
  dsimp only
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x) _) (sq_nonneg _)

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

def symmetrizedTruncatedMatrix (N : ℕ) (r : Fin k) (R : ℝ) (x : Ω×Ω) : Matrix (Fin N) (Fin N) ℂ :=
  W.truncatedMatrix N r R x.1-W.truncatedMatrix N r R x.2

theorem symmetrizedTruncatedMatrix_hermitian (N : ℕ) (r : Fin k) (R : ℝ) (x : Ω×Ω) :
    (W.symmetrizedTruncatedMatrix N r R x).IsHermitian :=
  (show (W.truncatedMatrix N r R x.1).IsHermitian from W.truncatedMatrix_hermitian N r R x.1).sub
    (show (W.truncatedMatrix N r R x.2).IsHermitian from W.truncatedMatrix_hermitian N r R x.2)

theorem measurable_truncatedMatrix (N : ℕ) (r : Fin k) (R : ℝ) :
    Measurable (W.truncatedMatrix N r R) :=
  measurable_pi_lambda _ (fun i=>measurable_pi_lambda _ (fun j=>W.truncatedMatrix_measurable N r R i j))

theorem measurable_symmetrizedTruncatedMatrix (N : ℕ) (r : Fin k) (R : ℝ) :
    Measurable (W.symmetrizedTruncatedMatrix N r R) :=
  ((W.measurable_truncatedMatrix N r R).comp measurable_fst).sub
    ((W.measurable_truncatedMatrix N r R).comp measurable_snd)

theorem norm_truncatedMatrix_le (N : ℕ) (r : Fin k) {R : ℝ} (hR : 0≤R) (ω : Ω) :
    ‖W.truncatedMatrix N r R ω‖≤(N:ℝ)*(2*R) :=
  opNorm_le_of_l2ActionBound _ (by positivity)
    (l2ActionBound_of_entry_norm_le _ _ (by positivity) (W.norm_truncatedMatrix_entry_le N r hR ω))

theorem norm_symmetrizedTruncatedMatrix_entry_le (N : ℕ) (r : Fin k) {R : ℝ}
    (hR : 0≤R) (x : Ω×Ω) (i j : Fin N) :
    ‖W.symmetrizedTruncatedMatrix N r R x i j‖≤4*R := by
  exact (norm_sub_le _ _).trans (by
    change ‖W.truncatedMatrix N r R x.1 i j‖+‖W.truncatedMatrix N r R x.2 i j‖≤_
    linarith [W.norm_truncatedMatrix_entry_le N r hR x.1 i j,
      W.norm_truncatedMatrix_entry_le N r hR x.2 i j])

theorem norm_symmetrizedTruncatedMatrix_le (N : ℕ) (r : Fin k) {R : ℝ} (hR : 0≤R) (x : Ω×Ω) :
    ‖W.symmetrizedTruncatedMatrix N r R x‖≤(N:ℝ)*(4*R) :=
  opNorm_le_of_l2ActionBound _ (by positivity)
    (l2ActionBound_of_entry_norm_le _ _ (by positivity)
      (W.norm_symmetrizedTruncatedMatrix_entry_le N r hR x))

theorem symmetrizedTruncatedMatrix_upper_independent (N : ℕ) (r : Fin k) (R : ℝ) :
    iIndepFun (fun a : UpperEntryIndex N=>fun x=>W.symmetrizedTruncatedMatrix N r R x a.val.1 a.val.2)
      (μ.prod μ) := by
  have h0 := (W.truncatedMatrix_independent N R).precomp
    (g := fun a : UpperEntryIndex N=>(r,a)) (fun a b h=>Prod.mk.inj h |>.2)
  have hp := independent_pairs_on_product _
    (fun a : UpperEntryIndex N=>W.truncatedMatrix_measurable N r R a.val.1 a.val.2) h0
  exact hp.comp (fun _ z=>z.1-z.2) (fun _=>measurable_fst.sub measurable_snd)

theorem symmetrizedTruncatedMatrix_moment_bound (N : ℕ) (hN : 0<N) (r : Fin k)
    {R : ℝ} (hR : 0<R) (i j : Fin N) (p : ℕ) (hp : 2≤p) :
    (∫x,‖W.symmetrizedTruncatedMatrix N r R x i j‖^p ∂μ.prod μ)≤
      (W.entryMomentConstant 2/((N:ℝ)*R^2))*(4*R)^p := by
  have hm : Measurable (fun x : Ω×Ω=>W.symmetrizedTruncatedMatrix N r R x i j) :=
    ((W.truncatedMatrix_measurable N r R i j).comp measurable_fst).sub
      ((W.truncatedMatrix_measurable N r R i j).comp measurable_snd)
  have hs := integral_norm_symmetrizedEntry_sq_le (W.truncatedMatrix_measurable N r R i j)
    (W.truncatedMatrix_moment_integrable N r hR.le i j 2) (by positivity : 0≤2*R)
    (fun ω=>W.norm_truncatedMatrix_entry_le N r hR.le ω i j)
  have h2 := W.truncatedMatrix_moment_le N hN r hR.le i j 0
  simp only [zero_add,pow_zero,one_mul] at h2
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hp
  have he : p=l+2 := by omega
  rw [he]
  calc
    _ ≤ (4*R)^l*(∫x,‖W.symmetrizedTruncatedMatrix N r R x i j‖^2 ∂μ.prod μ) :=
      integral_bounded_norm_pow_add_two_le hm (by positivity)
        (fun x=>W.norm_symmetrizedTruncatedMatrix_entry_le N r hR.le x i j) l
    _ ≤ (4*R)^l*(4*(4*W.entryMomentConstant 2/(N:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hs.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := by
      rw [pow_add]
      have hn : (N:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hN
      field_simp only [hn,ne_of_gt hR,pow_ne_zero 2 (ne_of_gt hR)]
      ring

theorem integral_truncatedMatrix_zero (N : ℕ) (r : Fin k) {R : ℝ} (hR : 0≤R) :
    (∫ω,W.truncatedMatrix N r R ω ∂μ)=0 := by
  have hi : Integrable (W.truncatedMatrix N r R) μ :=
    (integrable_const ((N:ℝ)*(2*R))).mono' (W.measurable_truncatedMatrix N r R).aestronglyMeasurable
      (Filter.Eventually.of_forall (W.norm_truncatedMatrix_le N r hR))
  apply Matrix.ext
  intro i j
  let L0 : Matrix (Fin N) (Fin N) ℂ→ₗ[ℝ] ℂ :=
    { toFun := fun A=>A i j
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  let L := L0.toContinuousLinearMap
  have he := L.integral_comp_comm hi
  change (∫ω,W.truncatedMatrix N r R ω i j ∂μ)=
    (∫ω,W.truncatedMatrix N r R ω ∂μ) i j at he
  rw [←he,W.truncatedMatrix_centered]
  rfl

theorem truncatedMatrix_symmetrization (N : ℕ) (r : Fin k) {R : ℝ} (hR : 0≤R) (p : ℕ) :
    (∫ω,‖W.truncatedMatrix N r R ω‖^p ∂μ)≤
      ∫x,‖W.symmetrizedTruncatedMatrix N r R x‖^p ∂μ.prod μ :=
  integral_norm_pow_le_symmetrized (W.measurable_truncatedMatrix N r R) (by positivity)
    (W.norm_truncatedMatrix_le N r hR) (W.integral_truncatedMatrix_zero N r hR) p

end WignerInput
end PolynomialWigner
