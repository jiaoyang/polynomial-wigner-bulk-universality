import PolynomialWigner.Reciprocal
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Constructive minimal reduction of finite state tuples

The reachable state space is the span of word-input vectors. Quotienting it by
the common kernel of all word-output rows constructs a reachable and observable
realization with exactly the same coefficients. No minimality premise is used.
-/
noncomputable section
namespace PolynomialWigner

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Every invariant subspace is invariant under every tuple word. -/
theorem TupleInvariant.word {A : ι → Module.End 𝕜 V} {W : Submodule 𝕜 V}
    (hW : TupleInvariant A W) (w : List ι) {v : V} (hv : v ∈ W) :
    wordProduct A w v ∈ W := by
  induction w with
  | nil => simpa [wordProduct] using hv
  | cons i w ih => simpa [wordProduct, Module.End.mul_apply] using hW i _ ih

theorem inputWordSpan_invariant (A : ι → Module.End 𝕜 V) (b : ι → V) :
    TupleInvariant A (inputWordSpan A b) := by
  intro i x hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨w, j⟩, rfl⟩ := hv
    have hh : wordProduct A (i :: w) (b j) ∈ inputWordSpan A b :=
      Submodule.subset_span ⟨(i :: w, j), rfl⟩
    simpa [wordProduct, Module.End.mul_apply] using hh
  | zero => simp
  | add x y _ _ ihx ihy => simpa using (inputWordSpan A b).add_mem ihx ihy
  | smul c x _ ih => simpa using (inputWordSpan A b).smul_mem c ih

theorem input_mem_inputWordSpan (A : ι → Module.End 𝕜 V) (b : ι → V) (i : ι) :
    b i ∈ inputWordSpan A b := by
  have hh : wordProduct A [] (b i) ∈ inputWordSpan A b :=
    Submodule.subset_span ⟨([], i), rfl⟩
  simpa [wordProduct] using hh

theorem inputWordSpan_le_of_invariant (A : ι → Module.End 𝕜 V) (b : ι → V)
    (W : Submodule 𝕜 V) (hW : TupleInvariant A W) (hb : ∀ i, b i ∈ W) :
    inputWordSpan A b ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨w, i⟩, rfl⟩
  exact hW.word w (hb i)

def reachableRestriction (A : ι → Module.End 𝕜 V) (b : ι → V) :
    ι → Module.End 𝕜 (inputWordSpan A b) :=
  fun i => (A i).restrict (inputWordSpan_invariant A b i)

def reachableInput (A : ι → Module.End 𝕜 V) (b : ι → V) : ι → inputWordSpan A b :=
  fun i => ⟨b i, input_mem_inputWordSpan A b i⟩

def reachableOutput (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    (inputWordSpan A b) →ₗ[𝕜] 𝕜 := c.comp (inputWordSpan A b).subtype

@[simp] theorem reachableRestriction_apply (A : ι → Module.End 𝕜 V) (b : ι → V)
    (i : ι) (v : inputWordSpan A b) :
    ((reachableRestriction A b i v : inputWordSpan A b) : V) = A i v := rfl

@[simp] theorem reachableRestriction_word (A : ι → Module.End 𝕜 V) (b : ι → V)
    (w : List ι) (v : inputWordSpan A b) :
    ((wordProduct (reachableRestriction A b) w v : inputWordSpan A b) : V) =
      wordProduct A w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [wordProduct, List.map_cons, List.prod_cons, Module.End.mul_apply,
      reachableRestriction_apply]
    exact congrArg (A i) ih

/-- Restriction to the word-input span is reachable by construction. -/
theorem reachable_restriction (A : ι → Module.End 𝕜 V) (b : ι → V) :
    Reachable (reachableRestriction A b) (reachableInput A b) := by
  intro W hW hb
  let Z := W.map (inputWordSpan A b).subtype
  have hZ : TupleInvariant A Z := by
    intro i v hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨reachableRestriction A b i x, hW i x hx, rfl⟩
  have hbZ (i : ι) : b i ∈ Z :=
    Submodule.mem_map.mpr ⟨reachableInput A b i, hb i, rfl⟩
  have hspan := inputWordSpan_le_of_invariant A b Z hZ hbZ
  apply top_unique
  intro v _
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp (hspan v.property)
  have he' : w = v := Subtype.ext he
  exact he' ▸ hw

theorem outputWordKernel_invariant (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) :
    TupleInvariant A (outputWordKernel A c) := by
  intro i v hv w
  have hh := hv (w ++ [i])
  simpa [wordProduct, List.map_append, List.prod_append, Module.End.mul_apply] using hh

theorem outputWordKernel_le_kernel (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) :
    outputWordKernel A c ≤ LinearMap.ker c := by
  intro v hv
  simpa [wordProduct] using hv []

def observableQuotient (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) :
    ι → Module.End 𝕜 (V ⧸ outputWordKernel A c) :=
  fun i => (outputWordKernel A c).mapQ (outputWordKernel A c) (A i)
    (outputWordKernel_invariant A c i)

def quotientInput (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    ι → V ⧸ outputWordKernel A c := fun i => (outputWordKernel A c).mkQ (b i)

def quotientOutput (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) :
    (V ⧸ outputWordKernel A c) →ₗ[𝕜] 𝕜 :=
  (outputWordKernel A c).liftQ c (outputWordKernel_le_kernel A c)

@[simp] theorem observableQuotient_mkQ (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜)
    (i : ι) (v : V) :
    observableQuotient A c i ((outputWordKernel A c).mkQ v) =
      (outputWordKernel A c).mkQ (A i v) := rfl

@[simp] theorem quotientOutput_mkQ (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) (v : V) :
    quotientOutput A c ((outputWordKernel A c).mkQ v) = c v := rfl

@[simp] theorem observableQuotient_word_mkQ (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜)
    (w : List ι) (v : V) :
    wordProduct (observableQuotient A c) w ((outputWordKernel A c).mkQ v) =
      (outputWordKernel A c).mkQ (wordProduct A w v) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [wordProduct, List.map_cons, List.prod_cons, Module.End.mul_apply] at ih ⊢
    rw [ih, observableQuotient_mkQ]

/-- Quotient by the word-output kernel is observable by construction. -/
theorem observable_quotient (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) :
    Observable (observableQuotient A c) (quotientOutput A c) := by
  intro W hW hker
  apply bot_unique
  intro y hy
  obtain ⟨v, rfl⟩ := (outputWordKernel A c).mkQ_surjective y
  have hv : v ∈ outputWordKernel A c := by
    intro w
    have hz := hker (hW.word w hy)
    change quotientOutput A c
      (wordProduct (observableQuotient A c) w ((outputWordKernel A c).mkQ v)) = 0 at hz
    simpa only [observableQuotient_word_mkQ, quotientOutput_mkQ] using hz
  exact (Submodule.Quotient.mk_eq_zero (outputWordKernel A c)).mpr hv

/-- Quotienting a reachable tuple by an invariant subspace preserves reachability. -/
theorem reachable_observableQuotient (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) (hreach : Reachable A b) :
    Reachable (observableQuotient A c) (quotientInput A b c) := by
  intro W hW hb
  let Z := W.comap (outputWordKernel A c).mkQ
  have hZ : TupleInvariant A Z := by
    intro i v hv
    change (outputWordKernel A c).mkQ (A i v) ∈ W
    rw [← observableQuotient_mkQ]
    exact hW i _ hv
  have hbZ (i : ι) : b i ∈ Z := hb i
  have hZtop : Z = ⊤ := hreach Z hZ hbZ
  apply top_unique
  intro y _
  obtain ⟨v, rfl⟩ := (outputWordKernel A c).mkQ_surjective y
  have hv : v ∈ Z := by rw [hZtop]; trivial
  exact hv

/-- The state space of the constructed reachable and observable reduction. -/
abbrev MinimalState (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :=
  (inputWordSpan A b) ⧸ outputWordKernel (reachableRestriction A b) (reachableOutput A b c)

def minimalTuple (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    ι → Module.End 𝕜 (MinimalState A b c) :=
  observableQuotient (reachableRestriction A b) (reachableOutput A b c)

def minimalInput (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    ι → MinimalState A b c :=
  quotientInput (reachableRestriction A b) (reachableInput A b) (reachableOutput A b c)

def minimalOutput (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    MinimalState A b c →ₗ[𝕜] 𝕜 :=
  quotientOutput (reachableRestriction A b) (reachableOutput A b c)

instance minimalState_finiteDimensional [FiniteDimensional 𝕜 V]
    (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    FiniteDimensional 𝕜 (MinimalState A b c) := inferInstance

theorem minimalTuple_reachable (A : ι → Module.End 𝕜 V) (b : ι → V)
    (c : V →ₗ[𝕜] 𝕜) : Reachable (minimalTuple A b c) (minimalInput A b c) :=
  reachable_observableQuotient _ _ _ (reachable_restriction A b)

theorem minimalTuple_observable (A : ι → Module.End 𝕜 V) (b : ι → V)
    (c : V →ₗ[𝕜] 𝕜) : Observable (minimalTuple A b c) (minimalOutput A b c) :=
  observable_quotient _ _

/-- Every word coefficient is preserved by the actual restriction and quotient. -/
theorem minimal_word_coefficient (A : ι → Module.End 𝕜 V) (b : ι → V)
    (c : V →ₗ[𝕜] 𝕜) (w : List ι) (i : ι) :
    minimalOutput A b c (wordProduct (minimalTuple A b c) w (minimalInput A b c i)) =
      c (wordProduct A w (b i)) := by
  simp only [minimalOutput, minimalTuple, minimalInput, quotientInput,
    observableQuotient_word_mkQ, quotientOutput_mkQ]
  change c ((wordProduct (reachableRestriction A b) w (reachableInput A b i) :
    inputWordSpan A b) : V) = _
  rw [reachableRestriction_word]
  rfl

/-- A nonzero nonconstant coefficient guarantees a nonzero reduced state space. -/
theorem minimalState_nontrivial_of_coefficient (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) (w : List ι) (i : ι)
    (hcoeff : c (wordProduct A w (b i)) ≠ 0) : Nontrivial (MinimalState A b c) := by
  apply nontrivial_of_ne (wordProduct (minimalTuple A b c) w (minimalInput A b c i)) 0
  intro heq
  apply hcoeff
  rw [← minimal_word_coefficient A b c w i, heq, map_zero]

/-- Polynomial coefficient termination implies joint nilpotency after the
constructed reduction. The reduction's minimality is proved, not assumed. -/
theorem minimalTuple_jointlyNilpotent_of_coefficients (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) (d : ℕ)
    (hcoeff : ∀ w : List ι, d ≤ w.length → ∀ i, c (wordProduct A w (b i)) = 0) :
    JointlyNilpotentAt (minimalTuple A b c) d := by
  apply jointlyNilpotentAt_of_eventually_zero_coefficients _ _ _
    (minimalTuple_reachable A b c) (minimalTuple_observable A b c) d
  intro w hw i
  rw [minimal_word_coefficient]
  exact hcoeff w hw i

/-- Combining the constructive reduction with Lemma 2.7 supplies the reciprocal
single-input descriptor and proves both minimality conditions. -/
theorem minimal_reciprocal_descriptor (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) (d : ℕ)
    (hcoeff : ∀ w : List ι, d ≤ w.length → ∀ i, c (wordProduct A w (b i)) = 0)
    (w : List ι) (i : ι) (hne : c (wordProduct A w (b i)) ≠ 0) :
    ∃ b₀ : MinimalState A b c,
      (∀ i, feedbackTuple (minimalTuple A b c) (minimalInput A b c) (minimalOutput A b c) i b₀ =
        minimalInput A b c i) ∧ (-minimalOutput A b c) b₀ = 1 ∧
      DescriptorReachable
        (feedbackTuple (minimalTuple A b c) (minimalInput A b c) (minimalOutput A b c)) b₀ ∧
      Observable (feedbackTuple (minimalTuple A b c) (minimalInput A b c) (minimalOutput A b c))
        (-minimalOutput A b c) := by
  letI := minimalState_nontrivial_of_coefficient A b c w i hne
  exact reciprocal_descriptor_minimality _ d
    (minimalTuple_jointlyNilpotent_of_coefficients A b c d hcoeff) _ _
    (minimalTuple_reachable A b c) (minimalTuple_observable A b c)

/-- The reduced state dimension cannot exceed the original state dimension. -/
theorem minimalState_finrank_le [FiniteDimensional 𝕜 V]
    (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    Module.finrank 𝕜 (MinimalState A b c) ≤ Module.finrank 𝕜 V :=
  (Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)

/-- The observability map records every word-output row. -/
def outputWordMap (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜) :
    V →ₗ[𝕜] (List ι → 𝕜) where
  toFun v w := c (wordProduct A w v)
  map_add' := by intro v u; ext w; simp
  map_smul' := by intro a v; ext w; simp

/-- Observable tuples inject into their word-output coordinate space. -/
theorem outputWordMap_injective (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜)
    (hobs : Observable A c) : Function.Injective (outputWordMap A c) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  apply observable_eq_zero_of_word_outputs A c hobs
  intro w
  exact congrFun hv w

/-- A coefficient-defined state space, independent of the chosen realization. -/
def coefficientHankelSpace (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    Submodule 𝕜 (List ι → 𝕜) :=
  Submodule.span 𝕜 (Set.range (fun t : List ι × ι =>
    fun w : List ι => c (wordProduct A (w ++ t.1) (b t.2))))

private theorem coefficientHankelSpace_eq_map (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    coefficientHankelSpace A b c = (inputWordSpan A b).map (outputWordMap A c) := by
  rw [inputWordSpan, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span 𝕜)
  apply congrArg Set.range
  funext t w
  simp [outputWordMap, wordProduct, List.map_append, List.prod_append, Module.End.mul_apply]

theorem coefficientHankelSpace_le_range (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) :
    coefficientHankelSpace A b c ≤ LinearMap.range (outputWordMap A c) := by
  rw [coefficientHankelSpace_eq_map]
  rw [← Submodule.map_top]
  exact Submodule.map_mono le_top

theorem coefficientHankelSpace_eq_range_of_reachable (A : ι → Module.End 𝕜 V)
    (b : ι → V) (c : V →ₗ[𝕜] 𝕜) (hreach : Reachable A b) :
    coefficientHankelSpace A b c = LinearMap.range (outputWordMap A c) := by
  rw [coefficientHankelSpace_eq_map, inputWordSpan_eq_top_of_reachable A b hreach,
    Submodule.map_top]

/-- Reachable and observable state spaces really have minimum dimension among
all finite-dimensional realizations of the same word coefficients. -/
theorem reachable_observable_minimum_dimension
    {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 U]
    (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (B : ι → Module.End 𝕜 U) (d : ι → U) (e : U →ₗ[𝕜] 𝕜)
    (hreach : Reachable A b) (hobs : Observable A c)
    (hcoeff : ∀ (w : List ι) (i : ι), c (wordProduct A w (b i)) = e (wordProduct B w (d i))) :
    Module.finrank 𝕜 V ≤ Module.finrank 𝕜 U := by
  have hh : coefficientHankelSpace A b c = coefficientHankelSpace B d e := by
    unfold coefficientHankelSpace
    apply congrArg (Submodule.span 𝕜)
    apply congrArg Set.range
    funext t w
    exact hcoeff (w ++ t.1) t.2
  calc
    Module.finrank 𝕜 V = Module.finrank 𝕜 (LinearMap.range (outputWordMap A c)) :=
      (LinearEquiv.ofInjective (outputWordMap A c) (outputWordMap_injective A c hobs)).finrank_eq
    _ = Module.finrank 𝕜 (coefficientHankelSpace A b c) := by
      rw [coefficientHankelSpace_eq_range_of_reachable A b c hreach]
    _ = Module.finrank 𝕜 (coefficientHankelSpace B d e) := by rw [hh]
    _ ≤ Module.finrank 𝕜 (LinearMap.range (outputWordMap B e)) :=
      Submodule.finrank_mono (coefficientHankelSpace_le_range B d e)
    _ ≤ Module.finrank 𝕜 U := LinearMap.finrank_range_le _

/-- The explicit reduction constructed above achieves the minimum possible
finite state dimension among all coefficient-equivalent realizations. -/
theorem minimalState_minimum_dimension
    {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 U]
    (A : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (B : ι → Module.End 𝕜 U) (d : ι → U) (e : U →ₗ[𝕜] 𝕜)
    (hcoeff : ∀ (w : List ι) (i : ι), c (wordProduct A w (b i)) = e (wordProduct B w (d i))) :
    Module.finrank 𝕜 (MinimalState A b c) ≤ Module.finrank 𝕜 U := by
  apply reachable_observable_minimum_dimension (minimalTuple A b c) (minimalInput A b c)
    (minimalOutput A b c) B d e (minimalTuple_reachable A b c) (minimalTuple_observable A b c)
  intro w i
  rw [minimal_word_coefficient]
  exact hcoeff w i

end PolynomialWigner
