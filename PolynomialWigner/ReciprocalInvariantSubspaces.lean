import PolynomialWigner.ReciprocalSeries
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The finite-dimensional obstructions used in the reciprocal factorization
criterion of Helton–Klep–Volčič. These are actual consequences of nilpotency,
reachability and observability; no free-locus factorization theorem is assumed. -/
noncomputable section
namespace PolynomialWigner
variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The sum of the ranges of a tuple. -/
def tupleRange (A : ι → Module.End 𝕜 V) : Submodule 𝕜 V := ⨆ i, LinearMap.range (A i)

theorem apply_mem_tupleRange (A : ι → Module.End 𝕜 V) (i : ι) (v : V) :
    A i v ∈ tupleRange A := (le_iSup (fun i => LinearMap.range (A i)) i) ⟨v, rfl⟩

theorem tupleRange_invariant (A : ι → Module.End 𝕜 V) : TupleInvariant A (tupleRange A) :=
  fun i v _ => apply_mem_tupleRange A i v

theorem dual_wordProduct (A : ι → Module.End 𝕜 V) (w : List ι) :
    wordProduct (fun i => (A i).dualMap) w = (wordProduct A w.reverse).dualMap := by
  induction w with
  | nil => ext f v; simp [wordProduct]
  | cons i w ih =>
    simp only [wordProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    ext f v
    simp [List.reverse_cons, List.map_append, List.prod_append, Module.End.mul_apply]

theorem jointlyNilpotent_dual (A : ι → Module.End 𝕜 V) (n : ℕ)
    (hn : JointlyNilpotentAt A n) : JointlyNilpotentAt (fun i => (A i).dualMap) n := by
  intro w hw
  rw [dual_wordProduct, hn _ (by simpa using hw)]
  ext f v
  simp

/-- A nilpotent tuple on a nonzero vector space has a nonzero common
annihilating functional, and therefore its ranges cannot span the whole space. -/
theorem tupleRange_ne_top_of_jointlyNilpotent [Nontrivial V]
    (A : ι → Module.End 𝕜 V) (n : ℕ) (hn : JointlyNilpotentAt A n) : tupleRange A ≠ ⊤ := by
  obtain ⟨f, hf, hAf⟩ := exists_common_kernel_of_jointlyNilpotentAt
    (fun i => (A i).dualMap) n (jointlyNilpotent_dual A n hn)
  have hker : tupleRange A ≤ LinearMap.ker f := by
    apply iSup_le
    intro i x hx
    obtain ⟨v, rfl⟩ := hx
    exact congrArg (fun g : Module.Dual 𝕜 V => g v) (hAf i)
  intro htop
  rw [htop] at hker
  apply hf
  ext v
  exact hker (Submodule.mem_top)

/-- The reciprocal tuple of a reachable nilpotent FM system has trivial
common kernel. This excludes nilpotent nonzero invariant restrictions. -/
theorem feedback_common_kernel_eq_zero [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b)
    (ho : Observable N c) (v : V) (hv : ∀ i, feedbackTuple N b c i v = 0) : v = 0 := by
  by_contra hne
  have hobs := (feedback_observable_iff N b c).mpr ho
  have hcv := observable_common_kernel_output_ne_zero (feedbackTuple N b c) c hobs hne hv
  have hb (i : ι) : b i ∈ tupleRange N := by
    have he : N i v = c v • b i := by
      have hh := hv i
      simpa only [feedbackTuple, LinearMap.sub_apply, LinearMap.smulRight_apply,
        sub_eq_zero] using hh
    have hh := apply_mem_tupleRange N i v
    rw [he] at hh
    exact (tupleRange N).smul_mem_iff hcv |>.mp hh
  exact tupleRange_ne_top_of_jointlyNilpotent N n hn (hr _ (tupleRange_invariant N) hb)

/-- No nonzero vector can be annihilated by every word of one fixed length in
the minimal reciprocal tuple. -/
theorem feedback_word_kernel_eq_zero [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c)
    (m : ℕ) (v : V) (hv : ∀ w, w.length = m → wordProduct (feedbackTuple N b c) w v = 0) : v = 0 := by
  by_contra hne
  obtain ⟨u, hu, hAu⟩ := exists_common_kernel_of_words_annihilate (feedbackTuple N b c) m v hne hv
  exact hu (feedback_common_kernel_eq_zero N b c n hn hr ho u hAu)

/-- The reciprocal tuple's ranges span the state space. This excludes
nilpotent nonzero quotients. -/
theorem feedback_tupleRange_eq_top [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c) :
    tupleRange (feedbackTuple N b c) = ⊤ := by
  obtain ⟨v, hNv, hcv⟩ := exists_normalized_common_kernel N n hn c ho
  apply (feedback_reachable_iff N b c).mpr hr _ (tupleRange_invariant _)
  intro i
  have hh := apply_mem_tupleRange (feedbackTuple N b c) i v
  have he : feedbackTuple N b c i v = -b i := by simp [feedbackTuple, hNv i, hcv]
  rw [he] at hh
  exact (tupleRange _).neg_mem_iff.mp hh

/-- Restriction of an invariant tuple to its invariant subspace. -/
def invariantRestriction (A : ι → Module.End 𝕜 V) (W : Submodule 𝕜 V) (hW : TupleInvariant A W) :
    ι → Module.End 𝕜 W := fun i => (A i).restrict (hW i)

theorem invariantRestriction_word (A : ι → Module.End 𝕜 V)
    (W : Submodule 𝕜 V) (hW : TupleInvariant A W) (w : List ι) (v : W) :
    (wordProduct (invariantRestriction A W hW) w v : V) = wordProduct A w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [wordProduct, List.map_cons, List.prod_cons, Module.End.mul_apply] at ih ⊢
    exact congrArg (A i) ih

theorem feedback_invariant_restriction_not_nilpotent [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c)
    (W : Submodule 𝕜 V) (hW : TupleInvariant (feedbackTuple N b c) W) (hWne : W ≠ ⊥) (m : ℕ) :
    ¬ JointlyNilpotentAt (invariantRestriction (feedbackTuple N b c) W hW) m := by
  intro hm
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  apply hne
  apply feedback_word_kernel_eq_zero N b c n hn hr ho m v
  intro w hw
  have he := congrArg (fun T : Module.End 𝕜 W => (T ⟨v, hv⟩ : V)) (hm w hw)
  simpa only [invariantRestriction_word] using he

/-- Quotient of a tuple by an invariant subspace. -/
def invariantQuotient (A : ι → Module.End 𝕜 V) (W : Submodule 𝕜 V) (hW : TupleInvariant A W) :
    ι → Module.End 𝕜 (V ⧸ W) := fun i => W.mapQ W (A i) (hW i)

theorem invariantQuotient_tupleRange_eq_top
    (A : ι → Module.End 𝕜 V) (hA : tupleRange A = ⊤)
    (W : Submodule 𝕜 V) (hW : TupleInvariant A W) :
    tupleRange (invariantQuotient A W hW) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨v, rfl⟩ := W.mkQ_surjective x
  have he : tupleRange A ≤ (tupleRange (invariantQuotient A W hW)).comap W.mkQ := by
    apply iSup_le
    intro i x hx
    obtain ⟨y, rfl⟩ := hx
    exact apply_mem_tupleRange (invariantQuotient A W hW) i (W.mkQ y)
  exact he (hA ▸ Submodule.mem_top)

theorem feedback_invariant_quotient_not_nilpotent [Nontrivial V]
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c)
    (W : Submodule 𝕜 V) (hW : TupleInvariant (feedbackTuple N b c) W) (hWne : W ≠ ⊤) (m : ℕ) :
    ¬ JointlyNilpotentAt (invariantQuotient (feedbackTuple N b c) W hW) m := by
  haveI : Nontrivial (V ⧸ W) := by
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ W := by
      by_contra hh
      push_neg at hh
      apply hWne
      ext v
      simp [hh v]
    refine ⟨⟨W.mkQ v, 0, ?_⟩⟩
    exact fun he => hv ((Submodule.Quotient.mk_eq_zero W).mp he)
  intro hm
  apply tupleRange_ne_top_of_jointlyNilpotent _ m hm
  exact invariantQuotient_tupleRange_eq_top _ (feedback_tupleRange_eq_top N b c n hn hr ho) W hW

/-- Applied to the actual constructed polynomial reciprocal descriptor. -/
theorem polynomialReciprocal_invariant_restriction_not_nilpotent {k : ℕ}
    (p : NCPolynomial k) (hnc : Nonconstant p)
    (W : Submodule ℂ (PolynomialMinimalState p))
    (hW : TupleInvariant (polynomialReciprocalTuple p) W) (hWne : W ≠ ⊥) (m : ℕ) :
    ¬ JointlyNilpotentAt (invariantRestriction (polynomialReciprocalTuple p) W hW) m := by
  letI := polynomialMinimalState_nontrivial p hnc
  exact feedback_invariant_restriction_not_nilpotent
    (polynomialMinimalTuple p) (polynomialMinimalInput p) (polynomialMinimalOutput p)
    (freeDegree p) (polynomialMinimalTuple_jointlyNilpotent p)
    (polynomialMinimalTuple_reachable p) (polynomialMinimalTuple_observable p) W hW hWne m

/-- Every nonzero quotient of the actual reciprocal tuple retains a nonnilpotent
coefficient block; this supplies the second nontrivial determinant factor. -/
theorem polynomialReciprocal_invariant_quotient_not_nilpotent {k : ℕ}
    (p : NCPolynomial k) (hnc : Nonconstant p)
    (W : Submodule ℂ (PolynomialMinimalState p))
    (hW : TupleInvariant (polynomialReciprocalTuple p) W) (hWne : W ≠ ⊤) (m : ℕ) :
    ¬ JointlyNilpotentAt (invariantQuotient (polynomialReciprocalTuple p) W hW) m := by
  letI := polynomialMinimalState_nontrivial p hnc
  exact feedback_invariant_quotient_not_nilpotent
    (polynomialMinimalTuple p) (polynomialMinimalInput p) (polynomialMinimalOutput p)
    (freeDegree p) (polynomialMinimalTuple_jointlyNilpotent p)
    (polynomialMinimalTuple_reachable p) (polynomialMinimalTuple_observable p) W hW hWne m

end PolynomialWigner
