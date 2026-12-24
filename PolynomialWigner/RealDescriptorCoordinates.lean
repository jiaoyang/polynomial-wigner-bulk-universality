import PolynomialWigner.MinimalSchurCoordinates
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A real coordinate choice for a minimal descriptor with real word
coefficients. The basis is selected from projected reachable words, avoiding
an assumed real structure or a second minimization. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- The reachable word projected into the output kernel. -/
def descriptorProjectedWord (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hb : c b=1) (w : List ι) : LinearMap.ker c :=
  ⟨descriptorKernelProjection b c (wordProduct A w b),descriptorKernelProjection_mem b c hb _⟩

theorem descriptorProjectedWord_span (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hb : c b=1) (hr : DescriptorReachable A b) :
    Submodule.span ℂ (Set.range (descriptorProjectedWord A b c hb))=⊤ := by
  let T : V →ₗ[ℂ] LinearMap.ker c :=
    (descriptorKernelProjection b c).codRestrict _ (descriptorKernelProjection_mem b c hb)
  have hsurj : Function.Surjective T := by
    intro y
    refine ⟨y,?_⟩
    exact Subtype.ext (descriptorKernelProjection_of_mem b c y y.property)
  have he := congrArg (Submodule.map T) (descriptor_word_span_eq_top A b hr)
  rw [Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr hsurj] at he
  simpa only [← Set.range_comp,Function.comp_def,T,descriptorProjectedWord] using he

/-- A spanning family of projected words supplies an actual auxiliary basis. -/
theorem exists_descriptorProjectedWord_basis [FiniteDimensional ℂ V]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (hb : c b=1) (hr : DescriptorReachable A b) :
    ∃ (B : Basis (Fin (Module.finrank ℂ (LinearMap.ker c))) ℂ (LinearMap.ker c)),
      ∀i,∃w,B i=descriptorProjectedWord A b c hb w := by
  classical
  have hspan : ⊤≤Submodule.span ℂ (Set.range (descriptorProjectedWord A b c hb)) :=
    le_of_eq (descriptorProjectedWord_span A b c hb hr).symm
  let J := ↥((linearIndepOn_empty ℂ (id : LinearMap.ker c → LinearMap.ker c)).extend
    (Set.empty_subset (Set.range (descriptorProjectedWord A b c hb))))
  let B : Basis J ℂ (LinearMap.ker c) := Basis.ofSpan hspan
  letI := B.linearIndependent.finite
  letI := Fintype.ofFinite J
  have hcard : Fintype.card J=Module.finrank ℂ (LinearMap.ker c) :=
    (Module.finrank_eq_card_basis B).symm
  let e := (Fintype.equivFin J).trans (finCongr hcard)
  refine ⟨B.reindex e,?_⟩
  intro i
  have hi := Basis.ofSpan_subset hspan ⟨e.symm i,rfl⟩
  obtain ⟨w,hw⟩ := hi
  refine ⟨w,?_⟩
  rw [Basis.reindex_apply]
  exact hw.symm

/-- Word-to-word Hankel pairings are real when the actual descriptor
coefficient series is real. -/
theorem descriptorHankelForm_word_pair_real (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hs : ∀w,c (wordProduct A w b)=star (c (wordProduct A w.reverse b)))
    (hreal : ∀w,star (c (wordProduct A w b))=c (wordProduct A w b))
    (u v : List ι) :
    star (descriptorHankelForm A b c hr (wordProduct A u b) (wordProduct A v b))=
      descriptorHankelForm A b c hr (wordProduct A u b) (wordProduct A v b) := by
  rw [descriptorHankelForm_word A b c hr hs]
  simpa only [wordProduct,List.map_append,List.prod_append,Module.End.mul_apply] using hreal (u.reverse++v)

/-- Projecting the first slot preserves reality of all pairings with words. -/
theorem descriptorHankelForm_projected_word_real (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hb : c b=1) (hr : DescriptorReachable A b)
    (hs : ∀w,c (wordProduct A w b)=star (c (wordProduct A w.reverse b)))
    (hreal : ∀w,star (c (wordProduct A w b))=c (wordProduct A w b))
    (u v : List ι) :
    star (descriptorHankelForm A b c hr (descriptorProjectedWord A b c hb u) (wordProduct A v b))=
      descriptorHankelForm A b c hr (descriptorProjectedWord A b c hb u) (wordProduct A v b) := by
  change star (descriptorHankelForm A b c hr
    (wordProduct A u b-c (wordProduct A u b) • b) (wordProduct A v b))=
      descriptorHankelForm A b c hr (wordProduct A u b-c (wordProduct A u b) • b) (wordProduct A v b)
  simp only [sub_eq_add_neg,←neg_smul,descriptorHankelForm_add_left A b c hr hs,
    descriptorHankelForm_smul_left A b c hr hs,star_add,star_mul,star_star,star_neg,
    descriptorHankelForm_input A b c hr hs,hreal,
    descriptorHankelForm_word_pair_real A b c hr hs hreal]
  ring

/-- Real pairings are preserved by projection in the second slot. -/
theorem descriptorHankelForm_real_projected_right (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hb : c b=1) (hr : DescriptorReachable A b)
    (hreal : ∀w,star (c (wordProduct A w b))=c (wordProduct A w b))
    (x : V) (v : List ι)
    (hxv : star (descriptorHankelForm A b c hr x (wordProduct A v b))=
      descriptorHankelForm A b c hr x (wordProduct A v b))
    (hxb : star (descriptorHankelForm A b c hr x b)=descriptorHankelForm A b c hr x b) :
    star (descriptorHankelForm A b c hr x (descriptorProjectedWord A b c hb v))=
      descriptorHankelForm A b c hr x (descriptorProjectedWord A b c hb v) := by
  change star (descriptorHankelForm A b c hr x (wordProduct A v b-c (wordProduct A v b) • b))=
    descriptorHankelForm A b c hr x (wordProduct A v b-c (wordProduct A v b) • b)
  simp only [sub_eq_add_neg,←neg_smul,descriptorHankelForm_add_right,
    descriptorHankelForm_smul_right,star_add,star_mul,star_neg,hreal,hxv,hxb]
  ring

/-- Real pairings are also preserved when an operator is applied after the
projection. This is the coefficient-matrix case. -/
theorem descriptorHankelForm_real_operator_projected_right (A : ι → Module.End ℂ V) (b : V)
    (c : V →ₗ[ℂ] ℂ) (hb : c b=1) (hr : DescriptorReachable A b)
    (hreal : ∀w,star (c (wordProduct A w b))=c (wordProduct A w b))
    (x : V) (r : ι) (v : List ι)
    (hxv : star (descriptorHankelForm A b c hr x (wordProduct A (r::v) b))=
      descriptorHankelForm A b c hr x (wordProduct A (r::v) b))
    (hxb : star (descriptorHankelForm A b c hr x (wordProduct A [r] b))=
      descriptorHankelForm A b c hr x (wordProduct A [r] b)) :
    star (descriptorHankelForm A b c hr x (A r (descriptorProjectedWord A b c hb v)))=
      descriptorHankelForm A b c hr x (A r (descriptorProjectedWord A b c hb v)) := by
  have he : A r (descriptorProjectedWord A b c hb v)=
      wordProduct A (r::v) b-c (wordProduct A v b) • wordProduct A [r] b := by
    simp [descriptorProjectedWord,descriptorKernelProjection_apply,wordProduct,Module.End.mul_apply]
  rw [he]
  simp only [sub_eq_add_neg,←neg_smul,descriptorHankelForm_add_right,
    descriptorHankelForm_smul_right,star_add,star_mul,star_neg,hreal,hxv,hxb]
  ring

/-- In a basis selected from projected words, the full distinguished-coordinate
Hankel metric and all its pencil coefficient matrices have real entries. -/
theorem descriptorProjectedWordBasis_matrices_real {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (hb : c b=1) (hr : DescriptorReachable A b)
    (hs : ∀w,c (wordProduct A w b)=star (c (wordProduct A w.reverse b)))
    (hreal : ∀w,star (c (wordProduct A w b))=c (wordProduct A w b))
    (B : Basis κ ℂ (LinearMap.ker c)) (hB : ∀i,∃w,B i=descriptorProjectedWord A b c hb w) :
    let B' := descriptorSchurBasis b c hb B
    let H := descriptorHankelMatrix A b c hr B'
    (∀i j,star (H i j)=H i j) ∧
    (∀r i j,star ((H*LinearMap.toMatrix B' B' (A r)) i j)=
      (H*LinearMap.toMatrix B' B' (A r)) i j) := by
  dsimp only
  have hword (i : Unit⊕κ) (w : List ι) :
      star (descriptorHankelForm A b c hr (descriptorSchurBasis b c hb B i) (wordProduct A w b))=
      descriptorHankelForm A b c hr (descriptorSchurBasis b c hb B i) (wordProduct A w b) := by
    cases i with
    | inl u => simpa only [descriptorSchurBasis_inl,descriptorHankelForm_input A b c hr hs] using hreal w
    | inr i =>
      obtain ⟨v,hv⟩ := hB i
      simpa only [descriptorSchurBasis_inr,hv] using descriptorHankelForm_projected_word_real A b c hb hr hs hreal v w
  have hbword (i : Unit⊕κ) :
      star (descriptorHankelForm A b c hr (descriptorSchurBasis b c hb B i) b)=
      descriptorHankelForm A b c hr (descriptorSchurBasis b c hb B i) b := by
    simpa [wordProduct] using hword i []
  constructor
  · intro i j
    change star (descriptorHankelForm A b c hr (descriptorSchurBasis b c hb B i) (descriptorSchurBasis b c hb B j))=
      descriptorHankelForm A b c hr (descriptorSchurBasis b c hb B i) (descriptorSchurBasis b c hb B j)
    cases j with
    | inl u => simpa only [descriptorSchurBasis_inl] using hbword i
    | inr j =>
      obtain ⟨v,hv⟩ := hB j
      simpa only [descriptorSchurBasis_inr,hv] using
        descriptorHankelForm_real_projected_right A b c hb hr hreal _ v (hword i v) (hbword i)
  · intro r i j
    rw [descriptorHankelMatrix_mul_toMatrix_apply]
    cases j with
    | inl u => simpa [wordProduct] using hword i [r]
    | inr j =>
      obtain ⟨v,hv⟩ := hB j
      simpa only [descriptorSchurBasis_inr,hv] using
        descriptorHankelForm_real_operator_projected_right A b c hb hr hreal _ r v (hword i (r::v)) (hword i [r])

end PolynomialWigner
