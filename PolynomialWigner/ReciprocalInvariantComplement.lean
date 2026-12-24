import PolynomialWigner.ReciprocalInvariantSubspaces
import Mathlib.Data.Set.Finite.Basic

/-!
# Invariant complements for nilpotent rank-one feedback

A maximal nilpotent-invariant subspace disjoint from a feedback-invariant
subspace is complementary to it. The proof enlarges the nilpotent subspace
using a common-kernel vector in its quotient; reachability and observability
exclude the only obstruction. No free-locus or polynomial factorization
principle is used.
-/
noncomputable section
namespace PolynomialWigner
variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Words commute with passage to an invariant quotient. -/
theorem invariantQuotient_word (A : ι → Module.End 𝕜 V) (S : Submodule 𝕜 V)
    (hS : TupleInvariant A S) (w : List ι) (v : V) :
    wordProduct (invariantQuotient A S hS) w (S.mkQ v) = S.mkQ (wordProduct A w v) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [wordProduct,List.map_cons,List.prod_cons,Module.End.mul_apply] at ih ⊢
    rw [ih]
    rfl

/-- Nilpotency passes to every invariant quotient. -/
theorem invariantQuotient_jointlyNilpotent (A : ι → Module.End 𝕜 V) (n : ℕ)
    (hn : JointlyNilpotentAt A n) (S : Submodule 𝕜 V) (hS : TupleInvariant A S) :
    JointlyNilpotentAt (invariantQuotient A S hS) n := by
  intro w hw
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := S.mkQ_surjective x
  rw [invariantQuotient_word,hn w hw]
  simp

/-- A proper invariant subspace of a nilpotent tuple admits a vector outside
it whose images under all generators lie inside it. -/
theorem exists_vector_mod_nilpotent_invariant (A : ι → Module.End 𝕜 V) (n : ℕ)
    (hn : JointlyNilpotentAt A n) (S : Submodule 𝕜 V) (hS : TupleInvariant A S)
    (hSne : S ≠ ⊤) : ∃ v : V, v ∉ S ∧ ∀ i, A i v ∈ S := by
  obtain ⟨x,hx⟩ : ∃ x : V, x ∉ S := by
    by_contra hh
    push_neg at hh
    apply hSne
    ext x
    simp [hh x]
  have hxq : S.mkQ x ≠ 0 := fun he => hx ((Submodule.Quotient.mk_eq_zero S).mp he)
  obtain ⟨y,hy,hAy⟩ := exists_common_kernel_of_words_annihilate
    (invariantQuotient A S hS) n (S.mkQ x) hxq (fun w hw => by
      rw [invariantQuotient_jointlyNilpotent A n hn S hS w hw]
      rfl)
  obtain ⟨v,rfl⟩ := S.mkQ_surjective y
  refine ⟨v,fun hv => hy ((Submodule.Quotient.mk_eq_zero S).mpr hv),?_⟩
  intro i
  exact (Submodule.Quotient.mk_eq_zero S).mp (hAy i)

/-- If the inputs lie in the sum, feedback invariance and nilpotent invariance
combine to give invariance under the original tuple. -/
theorem feedback_sup_invariant_of_inputs (N : ι → Module.End 𝕜 V) (b : ι → V)
    (c : V →ₗ[𝕜] 𝕜) (W S : Submodule 𝕜 V)
    (hW : TupleInvariant (feedbackTuple N b c) W) (hS : TupleInvariant N S)
    (hb : ∀ i, b i ∈ W ⊔ S) : TupleInvariant N (W ⊔ S) := by
  intro i v hv
  obtain ⟨w,hw,s,hs,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  apply (W ⊔ S).add_mem _ (Submodule.mem_sup_right (hS i s hs))
  have he : N i w = feedbackTuple N b c i w + c w • b i := by simp [feedbackTuple]
  rw [he]
  exact (W ⊔ S).add_mem (Submodule.mem_sup_left (hW i w hw)) ((W ⊔ S).smul_mem _ (hb i))

/-- A quotient-kernel vector cannot lie in a proper sum of a feedback-invariant
space and a disjoint nilpotent-invariant space. -/
theorem nilpotent_kernel_lift_not_mem_feedback_sup
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (hr : Reachable N b) (ho : Observable N c) (W S : Submodule 𝕜 V)
    (hW : TupleInvariant (feedbackTuple N b c) W) (hS : TupleInvariant N S)
    (hd : Disjoint W S) (hproper : W ⊔ S ≠ ⊤)
    (v : V) (hv : v ∉ S) (hNv : ∀ i, N i v ∈ S) : v ∉ W ⊔ S := by
  intro hvs
  obtain ⟨w,hw,s,hs,hws⟩ := Submodule.mem_sup.mp hvs
  have hNw (i : ι) : N i w ∈ S := by
    have hh := S.sub_mem (hNv i) (hS i s hs)
    rw [← hws,map_add,add_sub_cancel_right] at hh
    exact hh
  have hwne : w ≠ 0 := by
    intro he
    apply hv
    rw [← hws,he,zero_add]
    exact hs
  have hcw : c w ≠ 0 := by
    intro hc
    have hker (i : ι) : N i w = 0 := by
      apply Submodule.disjoint_def.mp hd _ _ (hNw i)
      simpa [feedbackTuple,hc] using hW i w hw
    exact (observable_common_kernel_output_ne_zero N c ho hwne hker) hc
  have hb (i : ι) : b i ∈ W ⊔ S := by
    have hh : c w • b i ∈ W ⊔ S := by
      have he : c w • b i = N i w - feedbackTuple N b c i w := by simp [feedbackTuple]
      rw [he]
      exact (W ⊔ S).sub_mem (Submodule.mem_sup_right (hNw i))
        (Submodule.mem_sup_left (hW i w hw))
    exact (W ⊔ S).smul_mem_iff hcw |>.mp hh
  exact hproper (hr _ (feedback_sup_invariant_of_inputs N b c W S hW hS hb) hb)


/-- A proper sum permits one more nilpotent-invariant direction while
preserving disjointness from the feedback-invariant space. -/
theorem enlarge_nilpotent_invariant_disjoint
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c)
    (W S : Submodule 𝕜 V) (hW : TupleInvariant (feedbackTuple N b c) W)
    (hS : TupleInvariant N S) (hd : Disjoint W S) (hproper : W ⊔ S ≠ ⊤) :
    ∃ T : Submodule 𝕜 V, S < T ∧ TupleInvariant N T ∧ Disjoint W T := by
  have hSne : S ≠ ⊤ := by intro hh; apply hproper; simp [hh]
  obtain ⟨v,hv,hNv⟩ := exists_vector_mod_nilpotent_invariant N n hn S hS hSne
  have hvWS := nilpotent_kernel_lift_not_mem_feedback_sup N b c hr ho W S hW hS hd hproper v hv hNv
  let T := S ⊔ Submodule.span 𝕜 {v}
  have hST : S < T := by
    apply lt_of_le_of_ne le_sup_left
    intro hh
    apply hv
    rw [hh]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  have hT : TupleInvariant N T := by
    intro i x hx
    obtain ⟨s,hs,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_add,map_smul]
    exact T.add_mem (Submodule.mem_sup_left (hS i s hs))
      (Submodule.mem_sup_left (S.smul_mem a (hNv i)))
  have hWT : Disjoint W T := by
    apply Submodule.disjoint_def.mpr
    intro w hw hwT
    obtain ⟨s,hs,u,hu,hsu⟩ := Submodule.mem_sup.mp hwT
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    have ha : a=0 := by
      by_contra hane
      apply hvWS
      apply (W ⊔ S).smul_mem_iff hane |>.mp
      have he : a • v = w-s := by rw [← hsu]; abel
      rw [he]
      exact (W ⊔ S).sub_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right hs)
    have hsw : s=w := by simpa only [ha,zero_smul,add_zero] using hsu
    exact Submodule.disjoint_def.mp hd w hw (hsw ▸ hs)
  exact ⟨T,hST,hT,hWT⟩

/-- Every invariant subspace of a minimal rank-one feedback perturbation of
a nilpotent tuple has a complement invariant under the nilpotent tuple.
This proves the invariant-complement principle directly in finite dimension. -/
theorem exists_nilpotent_invariant_complement_of_feedback [FiniteDimensional 𝕜 V]
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c)
    (W : Submodule 𝕜 V) (hW : TupleInvariant (feedbackTuple N b c) W) :
    ∃ S : Submodule 𝕜 V, TupleInvariant N S ∧ IsCompl W S := by
  classical
  let D : Set (Submodule 𝕜 V) := {S | TupleInvariant N S ∧ Disjoint W S}
  have hD : D.Nonempty := by
    refine ⟨⊥,?_,disjoint_bot_right⟩
    intro i v hv
    have hv0 : v=0 := hv
    simp [hv0]
  have hfinite : ((fun S : Submodule 𝕜 V => Module.finrank 𝕜 S) '' D).Finite :=
    (Set.finite_Iic (Module.finrank 𝕜 V)).subset (by
      rintro _ ⟨S,hS,rfl⟩
      exact Submodule.finrank_le S)
  obtain ⟨S,hS,hmax⟩ := Set.Finite.exists_maximal_wrt'
    (fun S : Submodule 𝕜 V => Module.finrank 𝕜 S) D hfinite hD
  refine ⟨S,hS.1,isCompl_iff.mpr ⟨hS.2,codisjoint_iff.mpr ?_⟩⟩
  by_contra hproper
  obtain ⟨T,hST,hT,hWT⟩ := enlarge_nilpotent_invariant_disjoint N b c n hn hr ho
    W S hW hS.1 hS.2 hproper
  have he := hmax T ⟨hT,hWT⟩ (Submodule.finrank_mono hST.le)
  exact (ne_of_lt (Submodule.finrank_lt_finrank_of_lt hST)) he

/-- The complement principle for the actual minimal polynomial reciprocal. -/
theorem polynomialReciprocal_exists_nilpotent_invariant_complement {k : ℕ}
    (p : NCPolynomial k) (W : Submodule ℂ (PolynomialMinimalState p))
    (hW : TupleInvariant (polynomialReciprocalTuple p) W) :
    ∃ S : Submodule ℂ (PolynomialMinimalState p),
      TupleInvariant (polynomialMinimalTuple p) S ∧ IsCompl W S :=
  exists_nilpotent_invariant_complement_of_feedback (polynomialMinimalTuple p)
    (polynomialMinimalInput p) (polynomialMinimalOutput p) (freeDegree p)
    (polynomialMinimalTuple_jointlyNilpotent p) (polynomialMinimalTuple_reachable p)
    (polynomialMinimalTuple_observable p) W hW

end PolynomialWigner
