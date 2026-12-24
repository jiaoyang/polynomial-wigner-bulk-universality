import PolynomialWigner.Minimality
import PolynomialWigner.Nilpotent

/-!
# The common-kernel vector and reciprocal descriptor realization

This proves the common-kernel argument in Lemma 2.7 and the identities (2.35).
The vector is constructed from joint nilpotency and is normalized using
observability. Reachability then transfers from the input tuple to the single
descriptor input. No common-kernel vector is assumed.
-/

noncomputable section
namespace PolynomialWigner

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The span of all states reached by words in the tuple from its FM inputs. -/
def inputWordSpan (N : ι → Module.End 𝕜 V) (b : ι → V) : Submodule 𝕜 V :=
  Submodule.span 𝕜 (Set.range (fun p : List ι × ι => wordProduct N p.1 (b p.2)))

/-- The invariant-subspace definition of reachability implies the usual
word-span formulation (2.32). -/
theorem inputWordSpan_eq_top_of_reachable
    (N : ι → Module.End 𝕜 V) (b : ι → V) (hreach : Reachable N b) :
    inputWordSpan N b = ⊤ := by
  apply hreach
  · intro i x hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨w, j⟩, rfl⟩ := hv
      have hh : wordProduct N (i :: w) (b j) ∈ inputWordSpan N b :=
        Submodule.subset_span ⟨(i :: w, j), rfl⟩
      simpa [wordProduct, Module.End.mul_apply] using hh
    | zero => simp
    | add x y _ _ ihx ihy => simpa using (inputWordSpan N b).add_mem ihx ihy
    | smul a x _ ih => simpa using (inputWordSpan N b).smul_mem a ih
  · intro i
    have hh : wordProduct N [] (b i) ∈ inputWordSpan N b :=
      Submodule.subset_span ⟨([], i), rfl⟩
    simpa [wordProduct] using hh

/-- The vectors annihilated by every output row `c N_w`. -/
def outputWordKernel (N : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) : Submodule 𝕜 V where
  carrier := {v | ∀ w : List ι, c (wordProduct N w v) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy w
    simp [map_add, hx w, hy w]
  smul_mem' := by
    intro a x hx w
    simp [map_smul, hx w]

/-- The invariant-subspace definition of observability gives the word-kernel
formulation (2.32). -/
theorem outputWordKernel_eq_bot_of_observable
    (N : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) (hobs : Observable N c) :
    outputWordKernel N c = ⊥ := by
  apply hobs
  · intro i v hv w
    have hh := hv (w ++ [i])
    simpa [wordProduct, List.map_append, List.prod_append, Module.End.mul_apply] using hh
  · intro v hv
    have hh := hv []
    simpa [wordProduct] using hh

theorem observable_eq_zero_of_word_outputs
    (N : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) (hobs : Observable N c)
    (v : V) (hv : ∀ w : List ι, c (wordProduct N w v) = 0) : v = 0 := by
  have hh : v ∈ outputWordKernel N c := hv
  rw [outputWordKernel_eq_bot_of_observable N c hobs] at hh
  exact hh

theorem reachable_end_eq_zero_of_word_inputs
    (N : ι → Module.End 𝕜 V) (b : ι → V) (hreach : Reachable N b)
    (T : Module.End 𝕜 V) (hT : ∀ (w : List ι) (i : ι), T (wordProduct N w (b i)) = 0) :
    T = 0 := by
  have hh : inputWordSpan N b ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨⟨w, i⟩, rfl⟩ := hv
    exact hT w i
  rw [inputWordSpan_eq_top_of_reachable N b hreach] at hh
  ext v
  exact hh (Submodule.mem_top)

/-- The coefficient argument preceding (2.34). If every sufficiently long FM
coefficient vanishes, reachability and observability force every sufficiently
long matrix word itself to vanish. A polynomial realization supplies the
coefficient-vanishing hypothesis; its construction is a separate obligation. -/
theorem jointlyNilpotentAt_of_eventually_zero_coefficients
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (hreach : Reachable N b) (hobs : Observable N c) (d : ℕ)
    (hcoeff : ∀ w : List ι, d ≤ w.length → ∀ i, c (wordProduct N w (b i)) = 0) :
    JointlyNilpotentAt N d := by
  intro w hw
  apply reachable_end_eq_zero_of_word_inputs N b hreach
  intro v i
  apply observable_eq_zero_of_word_outputs N c hobs
  intro u
  have hh := hcoeff (u ++ w ++ v) (by simp only [List.length_append]; omega) i
  simpa [wordProduct, List.map_append, List.prod_append, Module.End.mul_apply] using hh

/-- If all words of a fixed length annihilate a nonzero vector, some nonzero
vector lies in every generator's kernel. Finite dimension is not needed. -/
theorem exists_common_kernel_of_words_annihilate (N : ι → Module.End 𝕜 V) (n : ℕ) :
    ∀ v : V, v ≠ 0 →
      (∀ w : List ι, w.length = n → wordProduct N w v = 0) →
      ∃ u : V, u ≠ 0 ∧ ∀ i, N i u = 0 := by
  classical
  induction n with
  | zero =>
    intro v hv h
    have hz : v = 0 := by simpa [wordProduct] using h [] rfl
    exact (hv hz).elim
  | succ n ih =>
    intro v hv h
    by_cases hker : ∀ i, N i v = 0
    · exact ⟨v, hv, hker⟩
    · push_neg at hker
      obtain ⟨i, hi⟩ := hker
      refine ih (N i v) hi ?_
      intro w hw
      have hz := h (w ++ [i]) (by simp [hw])
      simpa [wordProduct, List.map_append, List.prod_append, Module.End.mul_apply] using hz

/-- A jointly nilpotent tuple on a nonzero vector space has a nonzero common
kernel. This supplies, rather than assumes, the vector used in Lemma 2.7. -/
theorem exists_common_kernel_of_jointlyNilpotentAt [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (n : ℕ) (hn : JointlyNilpotentAt N n) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, N i v = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply exists_common_kernel_of_words_annihilate N n v hv
  intro w hw
  rw [hn w hw]
  rfl

/-- Observability prevents a nonzero common-kernel vector from lying in the
output kernel. Its one-dimensional span would otherwise be unobservable. -/
theorem observable_common_kernel_output_ne_zero
    (N : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) (hc : Observable N c)
    {v : V} (hv : v ≠ 0) (hNv : ∀ i, N i v = 0) : c v ≠ 0 := by
  intro hcv
  let W : Submodule 𝕜 V := Submodule.span 𝕜 {v}
  have hWker (i : ι) : W ≤ LinearMap.ker (N i) :=
    (Submodule.span_singleton_le_iff_mem v (LinearMap.ker (N i))).mpr (hNv i)
  have hWinv : TupleInvariant N W := by
    intro i x hx
    have hz : N i x = 0 := hWker i hx
    rw [hz]
    exact W.zero_mem
  have hWout : W ≤ LinearMap.ker c :=
    (Submodule.span_singleton_le_iff_mem v (LinearMap.ker c)).mpr hcv
  have hWzero := hc W hWinv hWout
  have hvmem : v ∈ W := Submodule.mem_span_singleton_self v
  rw [hWzero] at hvmem
  exact hv hvmem

/-- A common-kernel vector normalized to have output exactly one. -/
theorem exists_normalized_common_kernel [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (n : ℕ) (hn : JointlyNilpotentAt N n)
    (c : V →ₗ[𝕜] 𝕜) (hc : Observable N c) :
    ∃ v : V, (∀ i, N i v = 0) ∧ c v = 1 := by
  obtain ⟨u, hu, hNu⟩ := exists_common_kernel_of_jointlyNilpotentAt N n hn
  have hcu := observable_common_kernel_output_ne_zero N c hc hu hNu
  refine ⟨(c u)⁻¹ • u, ?_, ?_⟩
  · intro i
    simp [map_smul, hNu i]
  · simp [map_smul, hcu]

/-- Equation (2.35): the reciprocal feedback tuple has a single descriptor
input producing every FM input, and the descriptor constant term is one. -/
theorem exists_reciprocal_descriptor_input [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (n : ℕ) (hn : JointlyNilpotentAt N n)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) (hc : Observable N c) :
    ∃ b₀ : V, (∀ i, feedbackTuple N b c i b₀ = b i) ∧ (-c) b₀ = 1 := by
  obtain ⟨v, hNv, hcv⟩ := exists_normalized_common_kernel N n hn c hc
  refine ⟨-v, ?_, ?_⟩
  · intro i
    simp [feedbackTuple, hNv i, hcv]
  · simp [hcv]

theorem observable_neg_iff (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) :
    Observable A (-c) ↔ Observable A c := by
  have hker : LinearMap.ker (-c) = LinearMap.ker c := by
    ext x
    simp
  simp only [Observable, hker]

/-- Every invariant subspace containing the descriptor input contains all FM
inputs when `Aᵢ b₀ = bᵢ`; thus FM reachability gives descriptor reachability. -/
theorem descriptorReachable_of_reachable
    (A : ι → Module.End 𝕜 V) (b : ι → V) (b₀ : V)
    (hA : ∀ i, A i b₀ = b i) (hreach : Reachable A b) :
    DescriptorReachable A b₀ := by
  intro W hW hb₀
  apply hreach W hW
  intro i
  rw [← hA i]
  exact hW i b₀ hb₀

/-- The minimality-preserving part of Lemma 2.7: a reachable and observable
jointly nilpotent FM tuple supplies a reachable and observable reciprocal
descriptor tuple on the very same state space. -/
theorem reciprocal_descriptor_minimality [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (n : ℕ) (hn : JointlyNilpotentAt N n)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (hreach : Reachable N b) (hobs : Observable N c) :
    ∃ b₀ : V, (∀ i, feedbackTuple N b c i b₀ = b i) ∧ (-c) b₀ = 1 ∧
      DescriptorReachable (feedbackTuple N b c) b₀ ∧
      Observable (feedbackTuple N b c) (-c) := by
  obtain ⟨b₀, hb₀, hc₀⟩ := exists_reciprocal_descriptor_input N n hn b c hobs
  refine ⟨b₀, hb₀, hc₀, ?_, ?_⟩
  · exact descriptorReachable_of_reachable _ b b₀ hb₀
      ((feedback_reachable_iff N b c).mpr hreach)
  · exact (observable_neg_iff _ c).mpr ((feedback_observable_iff N b c).mpr hobs)

/-- The reciprocal descriptor construction directly from eventual vanishing of
the FM coefficients, with joint nilpotency discharged by the preceding proof. -/
theorem reciprocal_descriptor_of_eventually_zero_coefficients [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (hreach : Reachable N b) (hobs : Observable N c) (d : ℕ)
    (hcoeff : ∀ w : List ι, d ≤ w.length → ∀ i, c (wordProduct N w (b i)) = 0) :
    ∃ b₀ : V, (∀ i, feedbackTuple N b c i b₀ = b i) ∧ (-c) b₀ = 1 ∧
      DescriptorReachable (feedbackTuple N b c) b₀ ∧
      Observable (feedbackTuple N b c) (-c) :=
  reciprocal_descriptor_minimality N d
    (jointlyNilpotentAt_of_eventually_zero_coefficients N b c hreach hobs d hcoeff)
    b c hreach hobs

end PolynomialWigner
