import PolynomialWigner.MinorResolventComparison

/-! Finite noncommutative resolvent expansions used in fluctuation averaging.

The expansion below is a telescoping expansion, rather than a formal infinite
series. Each correction inserts the newly exposed row and gains at least one
off-diagonal resolvent factor. The statements hold over arbitrary rings and
therefore retain the order of the internal matrix factors. -/
noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace PolynomialWigner
namespace FluctuationWord

variable {ι R : Type*} [DecidableEq ι]

/-- An inverse diagonal block or an off-diagonal block of a deleted minor. -/
inductive Atom (ι : Type*)
  | inverse (deleted : Finset ι) (i : ι)
  | off (deleted : Finset ι) (i j : ι)
  deriving DecidableEq

def Atom.degree : Atom ι → ℕ
  | .inverse _ _ => 0
  | .off _ _ _ => 1

def Atom.delete (a : ι) : Atom ι → Atom ι
  | .inverse S i => .inverse (insert a S) i
  | .off S i j => .off (insert a S) i j

/-- A row not yet exposed, absent from the endpoints and the minor labels. -/
def Atom.Fresh (a : ι) : Atom ι → Prop
  | .inverse S i => a ∉ S ∧ a ≠ i
  | .off S i j => a ∉ S ∧ a ≠ i ∧ a ≠ j

def Atom.correction (a : ι) : Atom ι → List (Atom ι)
  | .inverse S i => [.inverse S i, .off S i a, .inverse S a,
      .off S a i, .inverse (insert a S) i]
  | .off S i j => [.off S i a, .inverse S a, .off S a j]

def Atom.sign : Atom ι → ℤ
  | .inverse _ _ => -1
  | .off _ _ _ => 1

def degree (w : List (Atom ι)) : ℕ := (w.map Atom.degree).sum

def delete (a : ι) (w : List (Atom ι)) : List (Atom ι) := w.map (Atom.delete a)

def Fresh (a : ι) (w : List (Atom ι)) : Prop := ∀ b ∈ w, b.Fresh a

def eval [Monoid R] (v : Atom ι → R) (w : List (Atom ι)) : R := (w.map v).prod

@[simp] theorem degree_nil : degree ([] : List (Atom ι)) = 0 := rfl
@[simp] theorem degree_cons (b : Atom ι) (w : List (Atom ι)) :
    degree (b::w) = b.degree + degree w := rfl
@[simp] theorem degree_append (u w : List (Atom ι)) : degree (u++w)=degree u+degree w := by
  simp [degree]
@[simp] theorem degree_delete (a : ι) (w : List (Atom ι)) : degree (delete a w)=degree w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [delete,Atom.delete,Atom.degree] using ih

@[simp] theorem eval_nil [Monoid R] (v : Atom ι → R) : eval v [] = 1 := rfl
@[simp] theorem eval_cons [Monoid R] (v : Atom ι → R) (b : Atom ι) (w : List (Atom ι)) :
    eval v (b::w)=v b*eval v w := rfl
@[simp] theorem eval_append [Monoid R] (v : Atom ι → R) (u w : List (Atom ι)) :
    eval v (u++w)=eval v u*eval v w := by simp [eval]

theorem Atom.correction_degree (a : ι) (b : Atom ι) :
    FluctuationWord.degree (b.correction a) = 2 := by cases b <;> rfl

theorem Atom.degree_le_one (b : Atom ι) : b.degree≤1 := by cases b <;> simp [Atom.degree]

/-- All non-base terms in the telescoping product expansion. A coefficient
is retained explicitly, so no commutativity of the evaluated blocks is used. -/
def corrections (a : ι) : List (Atom ι) → List (ℤ × List (Atom ι))
  | [] => []
  | b::w => (b.sign,b.correction a++w) ::
      (corrections a w).map (fun t => (t.1,b.delete a::t.2))

@[simp] theorem corrections_length (a : ι) (w : List (Atom ι)) :
    (corrections a w).length=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [corrections,ih]

theorem corrections_sign (a : ι) (w : List (Atom ι)) (t : ℤ × List (Atom ι))
    (ht : t∈corrections a w) : t.1=1 ∨ t.1= -1 := by
  induction w generalizing t with
  | nil => simp [corrections] at ht
  | cons b w ih =>
    simp only [corrections,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨s,hs,rfl⟩
    · cases b <;> simp [Atom.sign]
    · exact ih s hs

/-- Every correction gains at least one off-diagonal block. For a word
without an off-diagonal block, the gain is two. -/
theorem corrections_degree (a : ι) (w : List (Atom ι)) (t : ℤ × List (Atom ι))
    (ht : t∈corrections a w) :
    degree w+1≤degree t.2 ∧ degree t.2≤degree w+2 ∧ 2≤degree t.2 := by
  induction w generalizing t with
  | nil => simp [corrections] at ht
  | cons b w ih =>
    simp only [corrections,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨s,hs,rfl⟩
    · simp only [degree_cons,degree_append,Atom.correction_degree]
      have := b.degree_le_one
      omega
    · obtain ⟨h₁,h₂,h₃⟩ := ih s hs
      have he : (b.delete a).degree=b.degree := by cases b <;> rfl
      simp only [degree_cons,he]
      omega

/-- The exponent used for a centered factor is one even when its resolvent
word has no off-diagonal block. Every correction improves this exponent. -/
theorem corrections_effective_degree (a : ι) (w : List (Atom ι))
    (t : ℤ × List (Atom ι)) (ht : t∈corrections a w) :
    max 1 (degree w)+1≤max 1 (degree t.2) := by
  obtain ⟨h₁,_,h₂⟩ := corrections_degree a w t ht
  omega

theorem corrections_word_length (a : ι) (w : List (Atom ι))
    (t : ℤ × List (Atom ι)) (ht : t∈corrections a w) :
    t.2.length≤w.length+4 := by
  induction w generalizing t with
  | nil => simp [corrections] at ht
  | cons b w ih =>
    simp only [corrections,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨s,hs,rfl⟩
    · cases b <;> simp [Atom.correction]
    · have := ih s hs
      simp only [List.length_cons]
      omega

/-- Exact finite expansion in an arbitrary ring. The only premises are the
single-block resolvent identities at the newly exposed row. -/
theorem eval_delete_add_corrections [Ring R] (v : Atom ι → R) (a : ι)
    (w : List (Atom ι))
    (hv : ∀b∈w, v b = v (b.delete a) + (b.sign : R)*eval v (b.correction a)) :
    eval v w = eval v (delete a w) +
      ((corrections a w).map (fun t => (t.1 : R)*eval v t.2)).sum := by
  induction w with
  | nil => simp [delete,corrections]
  | cons b w ih =>
    have hb := hv b (by simp)
    have hw := ih (fun c hc=>hv c (List.mem_cons_of_mem b hc))
    simp only [corrections,List.map_cons,List.map_map,List.sum_cons,eval_append,
      delete,List.map_cons,eval_cons]
    rw [hb,add_mul,hw]
    have hs : ((corrections a w).map
        (fun x => ((x.1 : R)*eval v (b.delete a::x.2)))).sum =
        v (b.delete a)*((corrections a w).map (fun x => (x.1:R)*eval v x.2)).sum := by
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      simp only [eval_cons]
      rw [←mul_assoc,(Int.cast_commute t.1 (v (b.delete a))).eq, mul_assoc]
    change _ = v (b.delete a)*eval v (delete a w) +
      ((b.sign:R)*(eval v (b.correction a)*(eval v (delete a w)+_)) +
       ((corrections a w).map (fun t => (t.1:R)*eval v (b.delete a::t.2))).sum)
    rw [hs]
    noncomm_ring

/-- The inverse-diagonal replacement follows algebraically from the
ordinary minor resolvent identity and the two diagonal inverse equations. -/
theorem inverse_replacement [Ring R] (g h d e u v s : R)
    (hd : d*g=1) (he : h*e=1) (hminor : g=h+u*s*v) :
    d=e-d*u*s*v*e := by
  have hh := congrArg (fun x=>d*x*e) hminor
  dsimp only at hh
  rw [hd,one_mul,mul_add,add_mul,mul_assoc d h e,he,mul_one] at hh
  calc
    d = e - d*(u*s*v)*e := eq_sub_of_add_eq hh.symm
    _ = _ := by noncomm_ring

/-- All block indices are present in the indicated minor. -/
def Atom.Valid : Atom ι → Prop
  | .inverse S i => i∉S
  | .off S i j => i∉S ∧ j∉S ∧ i≠j

/-- A factor rooted at `i` can contain only that root and previously exposed
labels; its deleted sets also consist of previously exposed labels. -/
def Atom.Supported (U : Finset ι) (i : ι) : Atom ι → Prop
  | .inverse S j => S⊆U ∧ j∈insert i U
  | .off S j l => S⊆U ∧ j∈insert i U ∧ l∈insert i U

theorem Atom.fresh_of_supported (U : Finset ι) (i a : ι) (b : Atom ι)
    (hb : b.Supported U i) (ha : a∉insert i U) : b.Fresh a := by
  cases b with
  | inverse S j =>
    obtain ⟨hS,hj⟩ := hb
    exact ⟨fun h=>ha (Finset.mem_insert_of_mem (hS h)),fun h=>ha (h ▸ hj)⟩
  | off S j l =>
    obtain ⟨hS,hj,hl⟩ := hb
    exact ⟨fun h=>ha (Finset.mem_insert_of_mem (hS h)),
      fun h=>ha (h ▸ hj),fun h=>ha (h ▸ hl)⟩

theorem Atom.delete_valid (a : ι) (b : Atom ι) (hb : b.Valid) (ha : b.Fresh a) :
    (b.delete a).Valid := by
  cases b <;> simp_all [Atom.Valid,Atom.Fresh,Atom.delete,ne_comm]

theorem Atom.correction_valid (a : ι) (b : Atom ι) (hb : b.Valid) (ha : b.Fresh a) :
    ∀c∈b.correction a,c.Valid := by
  cases b <;> simp_all [Atom.Valid,Atom.Fresh,Atom.correction,ne_comm]

theorem Atom.supported_mono {U V : Finset ι} (i : ι) (b : Atom ι)
    (hUV : U⊆V) (hb : b.Supported U i) : b.Supported V i := by
  have hsub := Finset.insert_subset_insert i hUV
  cases b with
  | inverse S j => exact ⟨hb.1.trans hUV,hsub hb.2⟩
  | off S j l => exact ⟨hb.1.trans hUV,hsub hb.2.1,hsub hb.2.2⟩

theorem Atom.delete_supported (U : Finset ι) (i a : ι) (b : Atom ι)
    (hb : b.Supported U i) : (b.delete a).Supported (insert a U) i := by
  have hsub := Finset.insert_subset_insert i (Finset.subset_insert a U)
  cases b with
  | inverse S j => exact ⟨Finset.insert_subset_insert a hb.1,hsub hb.2⟩
  | off S j l => exact ⟨Finset.insert_subset_insert a hb.1,hsub hb.2.1,hsub hb.2.2⟩

theorem Atom.correction_supported (U : Finset ι) (i a : ι) (b : Atom ι)
    (hb : b.Supported U i) : ∀c∈b.correction a,c.Supported (insert a U) i := by
  have hsub : insert i U⊆insert i (insert a U) :=
    Finset.insert_subset_insert i (Finset.subset_insert a U)
  have ha : a∈insert i (insert a U) := by simp
  cases b with
  | inverse S j =>
    obtain ⟨hS,hj⟩ := hb
    have hS' := hS.trans (Finset.subset_insert a U)
    have hj' := hsub hj
    simp only [Atom.correction,List.mem_cons,List.mem_singleton,forall_eq_or_imp,Atom.Supported,
      List.not_mem_nil,forall_false,forall_const,and_true]
    exact ⟨⟨hS',hj'⟩,⟨hS',hj',ha⟩,⟨hS',ha⟩,⟨hS',ha,hj'⟩,
      ⟨Finset.insert_subset_insert a hS,hj'⟩,fun _=>trivial⟩
  | off S j l =>
    obtain ⟨hS,hj,hl⟩ := hb
    have hS' := hS.trans (Finset.subset_insert a U)
    simp only [Atom.correction,List.mem_cons,List.mem_singleton,forall_eq_or_imp,Atom.Supported,
      List.not_mem_nil,forall_false,forall_const,and_true]
    exact ⟨⟨hS',hsub hj,ha⟩,⟨hS',ha⟩,⟨hS',ha,hsub hl⟩,fun _=>trivial⟩

theorem corrections_valid (a : ι) (w : List (Atom ι))
    (hw : ∀b∈w,b.Valid) (ha : Fresh a w)
    (t : ℤ × List (Atom ι)) (ht : t∈corrections a w) : ∀b∈t.2,b.Valid := by
  induction w generalizing t with
  | nil => simp [corrections] at ht
  | cons b w ih =>
    simp only [corrections,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨s,hs,rfl⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc|hc
      · exact b.correction_valid a (hw b (by simp)) (ha b (by simp)) c hc
      · exact hw c (List.mem_cons_of_mem _ hc)
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact b.delete_valid a (hw b (by simp)) (ha b (by simp))
      · exact ih (fun c hc=>hw c (List.mem_cons_of_mem _ hc))
          (fun c hc=>ha c (List.mem_cons_of_mem _ hc)) s hs c hc

theorem corrections_supported (U : Finset ι) (i a : ι) (w : List (Atom ι))
    (hw : ∀b∈w,b.Supported U i)
    (t : ℤ × List (Atom ι)) (ht : t∈corrections a w) :
    ∀b∈t.2,b.Supported (insert a U) i := by
  induction w generalizing t with
  | nil => simp [corrections] at ht
  | cons b w ih =>
    simp only [corrections,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨s,hs,rfl⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc|hc
      · exact b.correction_supported U i a (hw b (by simp)) c hc
      · exact c.supported_mono i (Finset.subset_insert a U) (hw c (List.mem_cons_of_mem _ hc))
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact b.delete_supported U i a (hw b (by simp))
      · exact ih (fun c hc=>hw c (List.mem_cons_of_mem _ hc)) s hs c hc

end FluctuationWord
end PolynomialWigner
