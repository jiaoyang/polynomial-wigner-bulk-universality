import PolynomialWigner_Paper.TwoIdentity
import PolynomialWigner_Paper.Boundary

/-! A uniform estimate up to the distinguished trace by perturbing an
injective map into a product. No choice of an eigenprojection is needed. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Matrix Filter
open scoped Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 900000
variable {k d : ℕ} {P : Pencil k d}

theorem traceJ (T : InternalMatrix d) : trace (distinguished d * T) = T 0 0 := by
  have he : distinguished d = Matrix.stdBasisMatrix 0 0 (1 : ℂ) := by
    ext i j
    simp [distinguished, Matrix.stdBasisMatrix, eq_comm]
  rw [he]
  exact trace_stdBasisMatrix_mul _ _ _

def Control (P : Pencil k d) (M N : InternalMatrix d) (a : ℂ) (C : ℝ) : Prop :=
  ∀ T, ‖T‖ ≤ C * (‖P.stability M N T‖ + ‖a * trace (distinguished d * T)‖)

theorem controlBase (M N : InternalMatrix d) (a : ℂ)
    (hi : ∀ T, P.stability M N T = 0 → a * trace (distinguished d * T) = 0 → T = 0) :
    ∃ C : ℝ, 0 < C ∧ Control P M N a C := by
  let F := (P.stabilityLM M N).prod (a • matrixTraceDual (distinguished d))
  have hf : LinearMap.ker F = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro T hT
    apply hi T (congrArg Prod.fst hT)
    rw [Matrix.trace_mul_comm]
    exact congrArg Prod.snd hT
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective hf
  let L := G.toContinuousLinearMap
  refine ⟨‖L‖+1,by positivity,fun T => ?_⟩
  have he : L (F T) = T := DFunLike.congr_fun hG T
  have hb : ‖F T‖ ≤ ‖P.stability M N T‖ + ‖a * trace (distinguished d * T)‖ := by
    rw [Matrix.trace_mul_comm]
    change max ‖P.stability M N T‖ ‖a * trace (T * distinguished d)‖ ≤ _
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc
    ‖T‖ = ‖L (F T)‖ := by rw [he]
    _ ≤ _ := (L.le_opNorm _).trans (mul_le_mul (by linarith) hb (norm_nonneg _) (by positivity))

theorem controlNear (M N : InternalMatrix d) (a : ℂ)
    (hi : ∀ T, P.stability M N T = 0 → a * trace (distinguished d * T) = 0 → T = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : InternalMatrix d × InternalMatrix d in 𝓝 (M,N),
      Control P p.1 p.2 a C := by
  obtain ⟨C,hC,h⟩ := controlBase M N a hi
  refine ⟨2*C,by positivity,?_⟩
  have hc := P.continuous_stabilityCLM.tendsto (M,N)
  have hp := hc.eventually (Metric.ball_mem_nhds (P.stabilityCLM M N)
    (by positivity : 0 < (2*C)⁻¹))
  filter_upwards [hp] with p hp
  have he : ‖P.stabilityCLM M N - P.stabilityCLM p.1 p.2‖ ≤ (2*C)⁻¹ := by
    rw [← dist_eq_norm,dist_comm]
    exact le_of_lt hp
  intro T
  have hb : ‖P.stability M N T - P.stability p.1 p.2 T‖ ≤ (2*C)⁻¹ * ‖T‖ :=
    ((P.stabilityCLM M N - P.stabilityCLM p.1 p.2).le_opNorm T).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hx := (norm_sub_norm_le (P.stability M N T) (P.stability p.1 p.2 T)).trans hb
  have ht := mul_le_mul_of_nonneg_left hx hC.le
  have heq : C * ((2*C)⁻¹ * ‖T‖) = ‖T‖/2 := by field_simp; ring
  rw [heq] at ht
  linarith [h T]

theorem controlSame (M : InternalMatrix d) {C : ℝ} (h : StableWithBound (P.stability M M) C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ p : InternalMatrix d × InternalMatrix d in 𝓝 (M,M),
      Control P p.1 p.2 0 L := by
  apply controlNear
  intro T he _
  have ht := h.norm_le T
  rw [he,norm_zero,mul_zero] at ht
  exact norm_le_zero_iff.mp ht

theorem controlMixed (M N : InternalMatrix d) (b : BoundaryData d)
    (h : ∀ T, P.stability M N T = 0 ↔ ∃ c : ℂ, T = c • b.P) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ p : InternalMatrix d × InternalMatrix d in 𝓝 (M,N),
      Control P p.1 p.2 1 L := by
  apply controlNear
  intro T he ht
  obtain ⟨c,rfl⟩ := (h T).mp he
  have hn : b.P 0 0 ≠ 0 := fun hz => by simpa [hz] using b.sigma_pos
  rw [one_mul, traceJ, Matrix.smul_apply,smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right hn,zero_smul]

theorem kernelPersistence (M N Q : InternalMatrix d) {C : ℝ} (h : Control P M N 1 C)
    (hf : P.stability M N Q = 0) (hq : Q 0 0 ≠ 0) :
    ∀ T, P.stability M N T = 0 ↔ ∃ c : ℂ, T = c • Q := by
  intro T
  change P.stabilityLM M N Q = 0 at hf
  change P.stabilityLM M N T = 0 ↔ _
  constructor
  · intro ht
    let c := T 0 0 / Q 0 0
    refine ⟨c,sub_eq_zero.mp ?_⟩
    have hb := h (T - c • Q)
    have hz : P.stability M N (T - c • Q) = 0 := by
      change P.stabilityLM _ _ _ = _
      rw [map_sub,map_smul,ht,hf,smul_zero,sub_zero]
    rw [hz,traceJ,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      show c * Q 0 0 = T 0 0 from div_mul_cancel₀ _ hq,sub_self,one_mul,
      norm_zero,norm_zero,add_zero,mul_zero] at hb
    exact norm_le_zero_iff.mp hb
  · rintro ⟨c,rfl⟩
    rw [map_smul,hf,smul_zero]

#print axioms kernelPersistence
#print axioms controlMixed
end PolynomialWigner.Paper45
