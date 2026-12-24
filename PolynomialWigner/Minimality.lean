import PolynomialWigner.Irreducibility
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Feedback and scalar shifts of minimal realizations

Reachability is expressed by the absence of a proper invariant subspace containing
the input vectors. Observability is expressed by the absence of a nonzero invariant
subspace in the output kernel. These are precisely the subspace criteria used in
the proofs of Lemmas 2.7 and 2.8. The file proves their preservation; constructing
a minimal Schur realization of a free polynomial remains a separate obligation.
-/

noncomputable section
namespace PolynomialWigner

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

def Reachable (A : ι → Module.End 𝕜 V) (b : ι → V) : Prop :=
  ∀ W : Submodule 𝕜 V, TupleInvariant A W → (∀ i, b i ∈ W) → W = ⊤

def DescriptorReachable (A : ι → Module.End 𝕜 V) (b : V) : Prop :=
  ∀ W : Submodule 𝕜 V, TupleInvariant A W → b ∈ W → W = ⊤

def Observable (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) : Prop :=
  ∀ W : Submodule 𝕜 V, TupleInvariant A W → W ≤ LinearMap.ker c → W = ⊥

def feedbackTuple (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    ι → Module.End 𝕜 V :=
  fun i => A i - c.smulRight (b i)

theorem feedback_invariant_containing_inputs (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) (W : Submodule 𝕜 V) (hb : ∀ i, b i ∈ W) :
    TupleInvariant (feedbackTuple A b c) W ↔ TupleInvariant A W := by
  constructor
  · intro h i x hx
    have h' := W.add_mem (h i x hx) (W.smul_mem (c x) (hb i))
    simpa [feedbackTuple] using h'
  · intro h i x hx
    exact W.sub_mem (h i x hx) (W.smul_mem (c x) (hb i))

theorem feedback_invariant_in_output_kernel (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) (W : Submodule 𝕜 V) (hc : W ≤ LinearMap.ker c) :
    TupleInvariant (feedbackTuple A b c) W ↔ TupleInvariant A W := by
  have he (x : V) (hx : x ∈ W) : c x = 0 := hc hx
  constructor <;> intro h i x hx <;> simpa [feedbackTuple, he x hx] using h i x hx

theorem feedback_reachable_iff (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    Reachable (feedbackTuple A b c) b ↔ Reachable A b := by
  constructor
  · intro h W hW hb
    exact h W ((feedback_invariant_containing_inputs A b c W hb).mpr hW) hb
  · intro h W hW hb
    exact h W ((feedback_invariant_containing_inputs A b c W hb).mp hW) hb

theorem feedback_observable_iff (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    Observable (feedbackTuple A b c) c ↔ Observable A c := by
  constructor
  · intro h W hW hc
    exact h W ((feedback_invariant_in_output_kernel A b c W hc).mpr hW) hc
  · intro h W hW hc
    exact h W ((feedback_invariant_in_output_kernel A b c W hc).mp hW) hc

/-- Rank-one inverse formula (2.37), as an actual linear equivalence. -/
def scalarShiftEquiv (b : V) (c : V →ₗ[𝕜] 𝕜) (t : 𝕜) (ht : 1 - t * c b ≠ 0) :
    V ≃ₗ[𝕜] V :=
  LinearEquiv.ofLinear
    (LinearMap.id + (t / (1 - t * c b)) • c.smulRight b)
    (LinearMap.id - t • c.smulRight b)
    (by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        map_sub, map_smul]
      match_scalars <;> field_simp [ht])
    (by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        map_add, map_smul]
      match_scalars
      all_goals field_simp [ht]
      all_goals ring)

@[simp] theorem scalarShiftEquiv_apply (b : V) (c : V →ₗ[𝕜] 𝕜) (t : 𝕜)
    (ht : 1 - t * c b ≠ 0) (x : V) :
    scalarShiftEquiv b c t ht x = x + (t / (1 - t * c b) * c x) • b := by
  simp [scalarShiftEquiv, smul_smul]

@[simp] theorem scalarShiftEquiv_symm_apply (b : V) (c : V →ₗ[𝕜] 𝕜) (t : 𝕜)
    (ht : 1 - t * c b ≠ 0) (x : V) :
    (scalarShiftEquiv b c t ht).symm x = x - (t * c x) • b := by
  simp [scalarShiftEquiv, smul_smul]

theorem scalarShift_invariant_containing_input (A : ι → Module.End 𝕜 V)
    (b : V) (c : V →ₗ[𝕜] 𝕜) (t : 𝕜) (ht : 1 - t * c b ≠ 0)
    (W : Submodule 𝕜 V) (hb : b ∈ W) :
    TupleInvariant (fun i => (scalarShiftEquiv b c t ht).toLinearMap.comp (A i)) W ↔
      TupleInvariant A W := by
  constructor
  · intro h i x hx
    have hh := W.sub_mem (h i x hx)
      (W.smul_mem (t * c (scalarShiftEquiv b c t ht (A i x))) hb)
    change scalarShiftEquiv b c t ht (A i x) -
      (t * c (scalarShiftEquiv b c t ht (A i x))) • b ∈ W at hh
    rw [← scalarShiftEquiv_symm_apply, LinearEquiv.symm_apply_apply] at hh
    exact hh
  · intro h i x hx
    change scalarShiftEquiv b c t ht (A i x) ∈ W
    rw [scalarShiftEquiv_apply]
    exact W.add_mem (h i x hx) (W.smul_mem _ hb)

theorem scalarShift_invariant_in_output_kernel (A : ι → Module.End 𝕜 V)
    (b : V) (c : V →ₗ[𝕜] 𝕜) (t : 𝕜) (ht : 1 - t * c b ≠ 0)
    (W : Submodule 𝕜 V) (hc : W ≤ LinearMap.ker c) :
    TupleInvariant (fun i => (scalarShiftEquiv b c t ht).toLinearMap.comp (A i)) W ↔
      TupleInvariant A W := by
  constructor
  · intro h i x hx
    have hh := h i x hx
    have hz : c (scalarShiftEquiv b c t ht (A i x)) = 0 := hc hh
    have he : (scalarShiftEquiv b c t ht).symm (scalarShiftEquiv b c t ht (A i x)) =
        scalarShiftEquiv b c t ht (A i x) := by
      rw [scalarShiftEquiv_symm_apply, hz, mul_zero, zero_smul, sub_zero]
    rw [LinearEquiv.symm_apply_apply] at he
    exact he.symm ▸ hh
  · intro h i x hx
    have hz : c (A i x) = 0 := hc (h i x hx)
    change scalarShiftEquiv b c t ht (A i x) ∈ W
    rw [scalarShiftEquiv_apply, hz, mul_zero, zero_smul, add_zero]
    exact h i x hx

theorem scalarShift_descriptor_reachable_iff (A : ι → Module.End 𝕜 V)
    (b : V) (c : V →ₗ[𝕜] 𝕜) (t : 𝕜) (ht : 1 - t * c b ≠ 0) :
    DescriptorReachable (fun i => (scalarShiftEquiv b c t ht).toLinearMap.comp (A i))
      ((1 - t * c b)⁻¹ • b) ↔ DescriptorReachable A b := by
  have hm (W : Submodule 𝕜 V) : (1 - t * c b)⁻¹ • b ∈ W ↔ b ∈ W :=
    W.smul_mem_iff (inv_ne_zero ht)
  constructor
  · intro h W hW hb
    exact h W ((scalarShift_invariant_containing_input A b c t ht W hb).mpr hW) ((hm W).mpr hb)
  · intro h W hW hb
    have hb' := (hm W).mp hb
    exact h W ((scalarShift_invariant_containing_input A b c t ht W hb').mp hW) hb'

theorem scalarShift_observable_iff (A : ι → Module.End 𝕜 V)
    (b : V) (c : V →ₗ[𝕜] 𝕜) (t : 𝕜) (ht : 1 - t * c b ≠ 0) :
    Observable (fun i => (scalarShiftEquiv b c t ht).toLinearMap.comp (A i)) c ↔ Observable A c := by
  constructor
  · intro h W hW hc
    exact h W ((scalarShift_invariant_in_output_kernel A b c t ht W hc).mpr hW) hc
  · intro h W hW hc
    exact h W ((scalarShift_invariant_in_output_kernel A b c t ht W hc).mp hW) hc

end PolynomialWigner
