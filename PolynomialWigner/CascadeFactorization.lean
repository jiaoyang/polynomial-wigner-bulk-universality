import PolynomialWigner.ReciprocalInvariantComplement
import Mathlib.LinearAlgebra.Projection

/-! Complementary minimal nilpotent subsystems and their exact cascade
factorization. The complement is constructed from invariant subspaces of the
actual reciprocal tuple. -/
noncomputable section
namespace PolynomialWigner

section LinearTransport
variable {𝕜 V U ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup U] [Module 𝕜 U]

theorem wordProduct_intertwine (A : ι → Module.End 𝕜 V) (B : ι → Module.End 𝕜 U)
    (f : V →ₗ[𝕜] U) (hf : ∀ i v, f (A i v)=B i (f v)) (w : List ι) (v : V) :
    f (wordProduct A w v)=wordProduct B w (f v) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [wordProduct,List.map_cons,List.prod_cons,Module.End.mul_apply] at ih ⊢
    rw [hf,ih]

theorem reachable_of_surjective_intertwine (A : ι → Module.End 𝕜 V)
    (B : ι → Module.End 𝕜 U) (b : ι → V) (f : V →ₗ[𝕜] U)
    (hf : Function.Surjective f) (hAB : ∀ i v, f (A i v)=B i (f v))
    (hr : Reachable A b) : Reachable B (fun i => f (b i)) := by
  intro S hS hb
  have he : S.comap f=⊤ := hr (S.comap f)
    (fun i v hv => by change f (A i v) ∈ S; rw [hAB]; exact hS i _ hv)
    (fun i => hb i)
  apply top_unique
  intro u _
  obtain ⟨v,rfl⟩ := hf u
  exact (show v ∈ S.comap f from he ▸ Submodule.mem_top)

theorem observable_of_injective_intertwine (A : ι → Module.End 𝕜 V)
    (B : ι → Module.End 𝕜 U) (c : U →ₗ[𝕜] 𝕜) (f : V →ₗ[𝕜] U)
    (hf : Function.Injective f) (hAB : ∀ i v, f (A i v)=B i (f v))
    (ho : Observable B c) : Observable A (c.comp f) := by
  intro S hS hker
  apply eq_bot_iff.mpr
  intro v hv
  apply hf
  rw [map_zero]
  apply observable_eq_zero_of_word_outputs B c ho
  intro w
  rw [← wordProduct_intertwine A B f hAB]
  exact hker (hS.word w hv)

theorem jointlyNilpotent_of_surjective_intertwine (A : ι → Module.End 𝕜 V)
    (B : ι → Module.End 𝕜 U) (f : V →ₗ[𝕜] U)
    (hf : Function.Surjective f) (hAB : ∀ i v, f (A i v)=B i (f v))
    (n : ℕ) (hn : JointlyNilpotentAt A n) : JointlyNilpotentAt B n := by
  intro w hw
  apply LinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := hf u
  rw [← wordProduct_intertwine A B f hAB,hn w hw]
  simp

theorem jointlyNilpotent_of_injective_intertwine (A : ι → Module.End 𝕜 V)
    (B : ι → Module.End 𝕜 U) (f : V →ₗ[𝕜] U)
    (hf : Function.Injective f) (hAB : ∀ i v, f (A i v)=B i (f v))
    (n : ℕ) (hn : JointlyNilpotentAt B n) : JointlyNilpotentAt A n := by
  intro w hw
  apply LinearMap.ext
  intro v
  apply hf
  rw [wordProduct_intertwine A B f hAB,hn w hw]
  simp

end LinearTransport

section ComplementarySystems
variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

def complementTuple (N : ι → Module.End 𝕜 V) (W S : Submodule 𝕜 V) (hc : IsCompl W S) :
    ι → Module.End 𝕜 W := fun i =>
  (W.linearProjOfIsCompl S hc).comp ((N i).comp W.subtype)

def complementInput (b : ι → V) (W S : Submodule 𝕜 V) (hc : IsCompl W S) : ι → W :=
  fun i => W.linearProjOfIsCompl S hc (b i)

def complementOutput (c : V →ₗ[𝕜] 𝕜) (W : Submodule 𝕜 V) : W →ₗ[𝕜] 𝕜 := c.comp W.subtype

/-- Projection along an invariant complement intertwines the tuple. -/
theorem complementTuple_projection (N : ι → Module.End 𝕜 V)
    (W S : Submodule 𝕜 V) (hc : IsCompl W S) (hS : TupleInvariant N S) (i : ι) (v : V) :
    W.linearProjOfIsCompl S hc (N i v) =
      complementTuple N W S hc i (W.linearProjOfIsCompl S hc v) := by
  have he := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hc v
  calc
    _ = W.linearProjOfIsCompl S hc (N i
      ((W.linearProjOfIsCompl S hc v : V)+(S.linearProjOfIsCompl W hc.symm v : V))) := by rw [he]
    _ = _ := by
      rw [map_add,map_add,Submodule.linearProjOfIsCompl_apply_right' hc _
        (hS i _ (S.linearProjOfIsCompl W hc.symm v).property),add_zero]
      rfl

/-- Inclusion of an invariant block intertwines its projected tuple. -/
theorem complementTuple_subtype (N : ι → Module.End 𝕜 V)
    (W S : Submodule 𝕜 V) (hc : IsCompl W S) (hW : TupleInvariant N W) (i : ι) (v : W) :
    (complementTuple N W S hc i v : V) = N i v := by
  change (W.linearProjOfIsCompl S hc (N i v) : V)=_
  have hh := Submodule.linearProjOfIsCompl_apply_left hc (⟨N i v,hW i v v.property⟩ : W)
  exact congrArg Subtype.val hh

/-- Rank-one feedback commutes with passage to either complementary block. -/
theorem complementTuple_feedback (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (W S : Submodule 𝕜 V) (hc : IsCompl W S) :
    complementTuple (feedbackTuple N b c) W S hc =
      feedbackTuple (complementTuple N W S hc) (complementInput b W S hc) (complementOutput c W) := by
  funext i
  apply LinearMap.ext
  intro v
  simp [complementTuple,feedbackTuple,complementInput,complementOutput,map_sub,map_smul]

/-- The two factors of the complementary cascade remain jointly nilpotent,
reachable and observable. These properties are inherited, not assumed. -/
theorem complement_systems_minimal_nilpotent
    (N : ι → Module.End 𝕜 V) (b : ι → V) (c : V →ₗ[𝕜] 𝕜)
    (n : ℕ) (hn : JointlyNilpotentAt N n) (hr : Reachable N b) (ho : Observable N c)
    (W S : Submodule 𝕜 V) (hc : IsCompl W S)
    (hW : TupleInvariant (feedbackTuple N b c) W) (hS : TupleInvariant N S) :
    (JointlyNilpotentAt (complementTuple N W S hc) n ∧
      Reachable (complementTuple N W S hc) (complementInput b W S hc) ∧
      Observable (complementTuple N W S hc) (complementOutput c W)) ∧
    (JointlyNilpotentAt (complementTuple N S W hc.symm) n ∧
      Reachable (complementTuple N S W hc.symm) (complementInput b S W hc.symm) ∧
      Observable (complementTuple N S W hc.symm) (complementOutput c S)) := by
  have hWn := jointlyNilpotent_of_surjective_intertwine N (complementTuple N W S hc)
    (W.linearProjOfIsCompl S hc) (Submodule.linearProjOfIsCompl_surjective hc)
    (complementTuple_projection N W S hc hS) n hn
  have hWr := reachable_of_surjective_intertwine N (complementTuple N W S hc) b
    (W.linearProjOfIsCompl S hc) (Submodule.linearProjOfIsCompl_surjective hc)
    (complementTuple_projection N W S hc hS) hr
  have hWo := observable_of_injective_intertwine
    (complementTuple (feedbackTuple N b c) W S hc) (feedbackTuple N b c) c W.subtype
    Subtype.val_injective (complementTuple_subtype _ W S hc hW) ((feedback_observable_iff N b c).mpr ho)
  rw [complementTuple_feedback] at hWo
  have hWo' := (feedback_observable_iff (complementTuple N W S hc)
    (complementInput b W S hc) (complementOutput c W)).mp hWo
  have hSn := jointlyNilpotent_of_injective_intertwine (complementTuple N S W hc.symm) N S.subtype
    Subtype.val_injective (complementTuple_subtype N S W hc.symm hS) n hn
  have hSr := reachable_of_surjective_intertwine (feedbackTuple N b c)
    (complementTuple (feedbackTuple N b c) S W hc.symm) b
    (S.linearProjOfIsCompl W hc.symm) (Submodule.linearProjOfIsCompl_surjective hc.symm)
    (complementTuple_projection _ S W hc.symm hW) ((feedback_reachable_iff N b c).mpr hr)
  rw [complementTuple_feedback] at hSr
  have hSr' := (feedback_reachable_iff (complementTuple N S W hc.symm)
    (complementInput b S W hc.symm) (complementOutput c S)).mp hSr
  have hSo := observable_of_injective_intertwine (complementTuple N S W hc.symm) N c S.subtype
    Subtype.val_injective (complementTuple_subtype N S W hc.symm hS) ho
  exact ⟨⟨hWn,hWr,hWo'⟩,hSn,hSr',hSo⟩

end ComplementarySystems

section CascadeSeries
variable {V₁ V₂ ι : Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]

/-- The lower triangular cascade with its actual rank-one coupling. -/
def cascadeTuple (A : ι → Module.End ℂ V₁) (D : ι → Module.End ℂ V₂)
    (b₂ : ι → V₂) (c₁ : V₁ →ₗ[ℂ] ℂ) : ι → Module.End ℂ (V₁ × V₂) := fun i =>
  ((A i).comp (LinearMap.fst ℂ V₁ V₂)).prod
    (((c₁.comp (LinearMap.fst ℂ V₁ V₂)).smulRight (b₂ i))+
      (D i).comp (LinearMap.snd ℂ V₁ V₂))

def cascadeInput (b₁ : ι → V₁) (b₂ : ι → V₂) : ι → V₁ × V₂ := fun i => (b₁ i,b₂ i)

@[simp] theorem cascadeTuple_apply (A : ι → Module.End ℂ V₁) (D : ι → Module.End ℂ V₂)
    (b₂ : ι → V₂) (c₁ : V₁ →ₗ[ℂ] ℂ) (i : ι) (v : V₁ × V₂) :
    cascadeTuple A D b₂ c₁ i v = (A i v.1,c₁ v.1 • b₂ i+D i v.2) := rfl

/-- The first cascade state is the original first-factor state. -/
theorem fmWordState_cascade_fst (A : ι → Module.End ℂ V₁) (D : ι → Module.End ℂ V₂)
    (b₁ : ι → V₁) (b₂ : ι → V₂) (c₁ : V₁ →ₗ[ℂ] ℂ) (w : List ι) :
    (fmWordState (cascadeTuple A D b₂ c₁) (cascadeInput b₁ b₂) w).1 = fmWordState A b₁ w := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    by_cases hw : w=[]
    · subst w; rfl
    · simp only [fmWordState,if_neg hw,cascadeTuple_apply,ih]

/-- The second cascade output is the second transfer plus its convolution
with the first transfer. This is the exact cross term in polynomial multiplication. -/
theorem fmWordSeries_cascade_second (A : ι → Module.End ℂ V₁) (D : ι → Module.End ℂ V₂)
    (b₁ : ι → V₁) (b₂ : ι → V₂) (c₁ : V₁ →ₗ[ℂ] ℂ) (d : V₂ →ₗ[ℂ] ℂ) (w : List ι) :
    fmWordSeries (cascadeTuple A D b₂ c₁) (cascadeInput b₁ b₂)
      (d.comp (LinearMap.snd ℂ V₁ V₂)) w =
    fmWordSeries D b₂ d w + wordConvolution (fmWordSeries D b₂ d) (fmWordSeries A b₁ c₁) w := by
  induction w generalizing d with
  | nil => simp [fmWordSeries,fmWordState,wordConvolution]
  | cons r w ih =>
    have hd : (fun v => fmWordSeries D b₂ d (r::v)) =
        (fun v => d (b₂ r)*wordSeriesUnit v + fmWordSeries D b₂ (d.comp (D r)) v) := by
      funext v
      exact fmWordSeries_derivative D b₂ d r v
    rw [wordConvolution]
    simp only [fmWordSeries,fmWordState,map_zero,zero_mul,zero_add]
    change _ = _ + wordConvolution (fun v => fmWordSeries D b₂ d (r::v)) (fmWordSeries A b₁ c₁) w
    rw [hd,wordConvolution_add_left,wordConvolution_smul_left,wordConvolution_unit_left]
    by_cases hw : w=[]
    · subst w
      simp [fmWordSeries,fmWordState,cascadeInput,wordConvolution,wordSeriesUnit]
    · simp only [if_neg hw,LinearMap.comp_apply,LinearMap.snd_apply,cascadeTuple_apply,map_add,map_smul,
        smul_eq_mul,fmWordState_cascade_fst]
      have hh := ih (d.comp (D r))
      simp only [fmWordSeries,LinearMap.comp_apply,LinearMap.snd_apply] at hh
      rw [hh]
      simp only [fmWordSeries]
      ring

/-- Multiplying the two constant-one transfer series gives the full cascade. -/
theorem fmWordSeries_cascade_product (A : ι → Module.End ℂ V₁) (D : ι → Module.End ℂ V₂)
    (b₁ : ι → V₁) (b₂ : ι → V₂) (c₁ : V₁ →ₗ[ℂ] ℂ) (c₂ : V₂ →ₗ[ℂ] ℂ) :
    (fun w => wordSeriesUnit w + fmWordSeries (cascadeTuple A D b₂ c₁)
      (cascadeInput b₁ b₂) (c₁.coprod c₂) w) =
    wordConvolution (fun w => wordSeriesUnit w+fmWordSeries D b₂ c₂ w)
      (fun w => wordSeriesUnit w+fmWordSeries A b₁ c₁ w) := by
  have hadd (f g h : List ι → ℂ) (w : List ι) :
      wordConvolution f (fun v => g v+h v) w = wordConvolution f g w+wordConvolution f h w := by
    induction w generalizing f with
    | nil => simp [wordConvolution,mul_add]
    | cons r w ih => simp only [wordConvolution,ih]; ring
  funext w
  rw [wordConvolution_add_left,wordConvolution_unit_left,hadd,wordConvolution_unit_right]
  have hs := fmWordSeries_cascade_second A D b₁ b₂ c₁ c₂ w
  simp only [fmWordSeries,LinearMap.comp_apply,LinearMap.snd_apply] at hs
  simp only [fmWordSeries,LinearMap.coprod_apply,fmWordState_cascade_fst]
  rw [hs]
  ring

end CascadeSeries

section ComplementCascade
variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- Linear intertwining carries the actual FM word states. -/
theorem fmWordState_intertwine {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : ι → Module.End ℂ V) (D : ι → Module.End ℂ U) (b : ι → V) (f : V →ₗ[ℂ] U)
    (hf : ∀ i v, f (A i v)=D i (f v)) (w : List ι) :
    f (fmWordState A b w)=fmWordState D (fun i => f (b i)) w := by
  cases w using List.reverseRecOn with
  | nil => simp [fmWordState]
  | append_singleton w r ih =>
    rw [fmWordState_append_singleton,fmWordState_append_singleton,wordProduct_intertwine A D f hf]

def complementCoordinates (W S : Submodule ℂ V) (hc : IsCompl W S) : V →ₗ[ℂ] W × S :=
  (W.linearProjOfIsCompl S hc).prod (S.linearProjOfIsCompl W hc.symm)

/-- The actual tuple has exactly the lower triangular cascade form in the
constructed complementary coordinates. -/
theorem complementCoordinates_intertwine
    (N : ι → Module.End ℂ V) (b : ι → V) (c : V →ₗ[ℂ] ℂ)
    (W S : Submodule ℂ V) (hc : IsCompl W S)
    (hW : TupleInvariant (feedbackTuple N b c) W) (hS : TupleInvariant N S)
    (i : ι) (v : V) :
    complementCoordinates W S hc (N i v) =
      cascadeTuple (complementTuple N W S hc) (complementTuple N S W hc.symm)
        (complementInput b S W hc.symm) (complementOutput c W) i
        (complementCoordinates W S hc v) := by
  apply Prod.ext
  · exact complementTuple_projection N W S hc hS i v
  · change S.linearProjOfIsCompl W hc.symm (N i v) =
      c (W.linearProjOfIsCompl S hc v) • S.linearProjOfIsCompl W hc.symm (b i) +
      S.linearProjOfIsCompl W hc.symm (N i (S.linearProjOfIsCompl W hc.symm v))
    have hp := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hc v
    have he (w : W) : N i w = feedbackTuple N b c i w+c w • b i := by simp [feedbackTuple]
    calc
      _ = S.linearProjOfIsCompl W hc.symm (N i
        ((W.linearProjOfIsCompl S hc v : V)+(S.linearProjOfIsCompl W hc.symm v : V))) := by rw [hp]
      _ = _ := by
        rw [map_add,map_add,he,map_add,
          Submodule.linearProjOfIsCompl_apply_right' hc.symm _
            (hW i _ (W.linearProjOfIsCompl S hc v).property),zero_add,map_smul]

/-- The output functional is exactly the sum of the two block outputs. -/
theorem complementCoordinates_output (c : V →ₗ[ℂ] ℂ)
    (W S : Submodule ℂ V) (hc : IsCompl W S) (v : V) :
    (complementOutput c W).coprod (complementOutput c S)
      (complementCoordinates W S hc v)=c v := by
  change c (W.linearProjOfIsCompl S hc v)+c (S.linearProjOfIsCompl W hc.symm v)=_
  rw [← map_add,Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hc v]

/-- The actual transfer series factors into the two constructed nilpotent
block transfers, in the correct noncommutative order. -/
theorem fmWordSeries_complement_product
    (N : ι → Module.End ℂ V) (b : ι → V) (c : V →ₗ[ℂ] ℂ)
    (W S : Submodule ℂ V) (hc : IsCompl W S)
    (hW : TupleInvariant (feedbackTuple N b c) W) (hS : TupleInvariant N S) :
    (fun w => wordSeriesUnit w+fmWordSeries N b c w) =
      wordConvolution
        (fun w => wordSeriesUnit w+fmWordSeries (complementTuple N S W hc.symm)
          (complementInput b S W hc.symm) (complementOutput c S) w)
        (fun w => wordSeriesUnit w+fmWordSeries (complementTuple N W S hc)
          (complementInput b W S hc) (complementOutput c W) w) := by
  rw [← fmWordSeries_cascade_product]
  funext w
  congr 1
  have hh := fmWordState_intertwine N
    (cascadeTuple (complementTuple N W S hc) (complementTuple N S W hc.symm)
      (complementInput b S W hc.symm) (complementOutput c W)) b (complementCoordinates W S hc)
    (complementCoordinates_intertwine N b c W S hc hW hS) w
  have he := congrArg ((complementOutput c W).coprod (complementOutput c S)) hh
  rw [complementCoordinates_output] at he
  exact he

end ComplementCascade
end PolynomialWigner
